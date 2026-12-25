#!/usr/bin/env python3
"""A small PDF text reader, standard library only, for the reader's guide to the two latest reports.

It reads what the reader's guide needs and no more: the page tree, each page's content streams (FlateDecode or
plain), its fonts (a ToUnicode map where the font has one, else WinAnsi or a /Differences encoding), and the
text-showing operators with their positions. It does not render, does not read object streams or cross-reference
streams (it finds objects by scanning for "N G obj"), and refuses a file that needs them rather than guess.

    pages(data) -> [[Run(x, y, size, text), ...] per page]

Coordinates are in default user space (points from the lower-left corner), from the text matrix and the current
transformation matrix; the size is the font size times the matrices' vertical scale.
"""
import re
import zlib
from collections import namedtuple

Run = namedtuple("Run", "x y size text")

_WS = b" \t\r\n\f\x00"
_DELIM = b"()<>[]{}/%"


class PdfError(Exception):
    pass


class Ref(namedtuple("Ref", "num gen")):
    pass


class Name(str):
    pass


class Op(str):
    pass


def _lex(data, i=0):
    """Tokens of PDF syntax: (kind, value, end). Kinds: num, name, str, op, and the brackets."""
    n = len(data)
    while i < n:
        c = data[i:i + 1]
        if c in (b" ", b"\t", b"\r", b"\n", b"\f", b"\x00"):
            i += 1
        elif c == b"%":
            while i < n and data[i:i + 1] not in (b"\r", b"\n"):
                i += 1
        elif data.startswith(b"<<", i):
            yield "<<", None, i + 2
            i += 2
        elif data.startswith(b">>", i):
            yield ">>", None, i + 2
            i += 2
        elif c in (b"[", b"]", b"{", b"}"):
            yield c.decode(), None, i + 1
            i += 1
        elif c == b"/":
            j = i + 1
            while j < n and data[j:j + 1] not in _WS and data[j:j + 1] not in _DELIM:
                j += 1
            raw = data[i + 1:j]
            yield "name", Name(re.sub(rb"#([0-9A-Fa-f]{2})", lambda m: bytes([int(m.group(1), 16)]), raw).decode("latin-1")), j
            i = j
        elif c == b"(":
            depth, j, out = 1, i + 1, bytearray()
            while j < n:
                ch = data[j]
                if ch == 0x5C:  # backslash
                    nx = data[j + 1:j + 2]
                    esc = {b"n": b"\n", b"r": b"\r", b"t": b"\t", b"b": b"\b", b"f": b"\f"}
                    if nx in esc:
                        out += esc[nx]
                        j += 2
                    elif nx in (b"\r", b"\n"):
                        j += 3 if data[j + 1:j + 3] == b"\r\n" else 2  # a line continuation
                    elif nx.isdigit():
                        m = re.match(rb"[0-7]{1,3}", data[j + 1:j + 4])
                        out.append(int(m.group(0), 8) & 0xFF)
                        j += 1 + len(m.group(0))
                    else:
                        out += nx
                        j += 2
                    continue
                if ch == 0x28:
                    depth += 1
                elif ch == 0x29:
                    depth -= 1
                    if depth == 0:
                        break
                out.append(ch)
                j += 1
            yield "str", bytes(out), j + 1
            i = j + 1
        elif c == b"<":
            j = data.index(b">", i)
            hexs = re.sub(rb"\s", b"", data[i + 1:j])
            if len(hexs) % 2:
                hexs += b"0"
            yield "str", bytes.fromhex(hexs.decode()), j + 1
            i = j + 1
        else:
            j = i
            while j < n and data[j:j + 1] not in _WS and data[j:j + 1] not in _DELIM:
                j += 1
            if j == i:
                raise PdfError(f"unexpected byte {data[i:i+1]!r} at {i}")
            tok = data[i:j].decode("latin-1")
            if re.fullmatch(r"[+-]?(\d+\.?\d*|\.\d+)", tok):
                yield "num", float(tok) if "." in tok else int(tok), j
            else:
                yield "op", Op(tok), j
            i = j


def _parse(tokens, first=None):
    """One object from the token iterator. Refs (N G R) are folded in arrays and dictionaries."""
    kind, val, end = first if first is not None else next(tokens)
    if kind == "<<":
        items = []
        for t in tokens:
            if t[0] == ">>":
                break
            items.append(_parse(tokens, t))
        items = _fold_refs(items)
        if len(items) % 2:
            raise PdfError("odd dictionary")
        return {items[k]: items[k + 1] for k in range(0, len(items), 2)}
    if kind == "[":
        items = []
        for t in tokens:
            if t[0] == "]":
                break
            items.append(_parse(tokens, t))
        return _fold_refs(items)
    if kind == "op":
        return {"true": True, "false": False, "null": None}.get(val, val)
    return val


def _fold_refs(items):
    out = []
    for it in items:
        if isinstance(it, Op) and it == "R" and len(out) >= 2 and isinstance(out[-1], int) and isinstance(out[-2], int):
            gen, num = out.pop(), out.pop()
            out.append(Ref(num, gen))
        else:
            out.append(it)
    return out


class Pdf:
    def __init__(self, data):
        if not data.startswith(b"%PDF-"):
            raise PdfError("not a PDF")
        self.data = data
        self.offsets = {}
        for m in re.finditer(rb"(?<![0-9])(\d+)\s+(\d+)\s+obj\b", data):
            self.offsets[int(m.group(1))] = m.end()  # a later definition (an incremental update) wins
        if re.search(rb"/Type\s*/ObjStm|/Type\s*/XRef\b", data):
            raise PdfError("object or cross-reference streams are not read by this reader")
        self.cache = {}
        trailer = data.rfind(b"trailer")
        if trailer < 0:
            raise PdfError("no trailer")
        self.trailer = _parse(_lex(data, trailer + len(b"trailer")))

    def get(self, obj):
        while isinstance(obj, Ref):
            if obj.num not in self.cache:
                if obj.num not in self.offsets:
                    raise PdfError(f"object {obj.num} not found")
                toks = _lex(self.data, self.offsets[obj.num])
                first = next(toks)
                val = _parse(toks, first)
                if isinstance(val, dict):
                    nxt = next(toks)
                    if nxt[0] == "op" and nxt[1] == "stream":
                        val = Stream(self, val, nxt[2])
                self.cache[obj.num] = val
            obj = self.cache[obj.num]
        return obj

    def pages(self):
        root = self.get(self.trailer["Root"])
        out = []

        def walk(node, inherited):
            node = self.get(node)
            res = node.get("Resources", inherited)
            if node.get("Type") == "Pages" or "Kids" in node:
                for kid in self.get(node["Kids"]):
                    walk(kid, res)
            else:
                out.append((node, self.get(res) if res is not None else {}))
        walk(root["Pages"], None)
        return out


class Stream:
    def __init__(self, pdf, d, start):
        self.pdf, self.dict = pdf, d
        data = pdf.data
        if data[start:start + 2] == b"\r\n":
            start += 2
        elif data[start:start + 1] in (b"\n", b"\r"):
            start += 1
        length = pdf.get(d.get("Length"))
        self.raw = data[start:start + length] if isinstance(length, int) else data[start:data.index(b"endstream", start)]

    def bytes(self):
        filt = self.pdf.get(self.dict.get("Filter"))
        filters = filt if isinstance(filt, list) else ([filt] if filt else [])
        out = self.raw
        for f in filters:
            if f != "FlateDecode":
                raise PdfError(f"filter {f} is not read by this reader")
            out = zlib.decompressobj().decompress(out)
        return out


WINANSI = {i: bytes([i]).decode("cp1252", "replace") for i in range(256)}
# Glyph names a /Differences array may use, beyond uniXXXX and single characters.
GLYPHS = {"space": " ", "hyphen": "-", "endash": "\u2013", "emdash": "\u2014", "slash": "/", "period": ".",
          "comma": ",", "colon": ":", "semicolon": ";", "parenleft": "(", "parenright": ")", "quoteright": "\u2019",
          "quoteleft": "\u2018", "quotedblleft": "\u201c", "quotedblright": "\u201d", "fi": "fi", "fl": "fl",
          "ff": "ff", "ffi": "ffi", "ffl": "ffl", "bar": "|", "question": "?", "exclam": "!", "plus": "+",
          "equal": "=", "numbersign": "#", "percent": "%", "ampersand": "&", "asterisk": "*", "bracketleft": "[",
          "bracketright": "]", "zero": "0", "one": "1", "two": "2", "three": "3", "four": "4", "five": "5",
          "six": "6", "seven": "7", "eight": "8", "nine": "9", "bullet": "\u2022", "periodcentered": "\u00b7",
          "dieresis": "\u00a8", "acute": "\u00b4", "less": "<", "greater": ">", "underscore": "_",
          "quotesingle": "'", "quotedbl": '"', "dotlessi": "\u0131"}


def _glyph(name):
    if name in GLYPHS:
        return GLYPHS[name]
    if len(name) == 1:
        return name
    m = re.fullmatch(r"uni([0-9A-F]{4})", name)
    return chr(int(m.group(1), 16)) if m else "\ufffd"


class Font:
    """Bytes of a string operand to text."""

    def __init__(self, pdf, d):
        d = pdf.get(d)
        self.width = 2 if d.get("Subtype") == "Type0" else 1
        self.map = None
        tu = d.get("ToUnicode")
        if tu is not None:
            self.map = self._cmap(pdf.get(tu).bytes())
        enc = pdf.get(d.get("Encoding"))
        self.base = dict(WINANSI)
        if isinstance(enc, dict):
            code = 0
            for it in pdf.get(enc.get("Differences")) or []:
                if isinstance(it, int):
                    code = it
                else:
                    self.base[code] = _glyph(it)
                    code += 1

    def _cmap(self, b):
        m = {}
        text = b.decode("latin-1")
        sp = re.search(r"begincodespacerange\s*<([0-9A-Fa-f]+)>", text)
        if sp:
            self.width = len(sp.group(1)) // 2
        for block in re.findall(r"beginbfchar(.*?)endbfchar", text, re.S):
            for src, dst in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]*)>", block):
                m[int(src, 16)] = _utf16(dst)
        for block in re.findall(r"beginbfrange(.*?)endbfrange", text, re.S):
            for lo, hi, dst in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(<[0-9A-Fa-f]*>|\[[^\]]*\])", block):
                lo, hi = int(lo, 16), int(hi, 16)
                if dst.startswith("["):
                    for k, d in enumerate(re.findall(r"<([0-9A-Fa-f]*)>", dst)):
                        m[lo + k] = _utf16(d)
                else:
                    base = _utf16(dst[1:-1])
                    for k in range(hi - lo + 1):
                        m[lo + k] = base[:-1] + chr(ord(base[-1]) + k) if base else ""
        return m

    def decode(self, b):
        w = self.width
        codes = [int.from_bytes(b[k:k + w], "big") for k in range(0, len(b) - w + 1, w)]
        if self.map is not None:
            return "".join(self.map.get(c, self.base.get(c, "\ufffd") if w == 1 else "\ufffd") for c in codes)
        return "".join(self.base.get(c, "\ufffd") for c in codes)


def _utf16(h):
    if not h:
        return ""
    return bytes.fromhex(h).decode("utf-16-be", "replace")


def _mul(a, b):
    return (a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3], a[2] * b[0] + a[3] * b[2],
            a[2] * b[1] + a[3] * b[3], a[4] * b[0] + a[5] * b[2] + b[4], a[4] * b[1] + a[5] * b[3] + b[5])


ID = (1, 0, 0, 1, 0, 0)


def page_runs(pdf, page, resources):
    contents = pdf.get(page.get("Contents"))
    parts = contents if isinstance(contents, list) else ([contents] if contents is not None else [])
    data = b"\n".join(pdf.get(p).bytes() for p in parts)
    fonts_d = pdf.get(resources.get("Font")) or {}
    fonts = {}
    runs = []
    stack, ctm = [], ID
    tm = tlm = ID
    font, size, leading = None, 0, 0
    operands = []
    toks = _lex(data)
    for t in toks:
        kind, val, _ = t
        if kind != "op" or val in ("true", "false", "null"):
            if kind in ("<<", "["):
                operands.append(_parse(toks, t))
            else:
                operands.append(val)
            continue
        op = val
        if op == "BI":  # inline image: skip to EI
            for t2 in toks:
                if t2[0] == "op" and t2[1] == "ID":
                    break
            rest = data.find(b"EI", t2[2])
            toks = _lex(data, rest + 2)
        elif op == "q":
            stack.append(ctm)
        elif op == "Q":
            ctm = stack.pop() if stack else ID
        elif op == "cm" and len(operands) >= 6:
            ctm = _mul(tuple(operands[-6:]), ctm)
        elif op == "BT":
            tm = tlm = ID
        elif op == "Tf" and len(operands) >= 2:
            name, size = operands[-2], operands[-1]
            if name not in fonts:
                fonts[name] = Font(pdf, fonts_d[name]) if name in fonts_d else None
            font = fonts[name]
        elif op == "TL" and operands:
            leading = operands[-1]
        elif op in ("Td", "TD") and len(operands) >= 2:
            tx, ty = operands[-2], operands[-1]
            if op == "TD":
                leading = -ty
            tlm = _mul((1, 0, 0, 1, tx, ty), tlm)
            tm = tlm
        elif op == "Tm" and len(operands) >= 6:
            tlm = tm = tuple(operands[-6:])
        elif op == "T*":
            tlm = _mul((1, 0, 0, 1, 0, -leading), tlm)
            tm = tlm
        elif op in ("Tj", "'", '"', "TJ") and operands:
            if op in ("'", '"'):
                tlm = _mul((1, 0, 0, 1, 0, -leading), tlm)
                tm = tlm
            arg = operands[-1]
            if op == "TJ":
                pieces = []
                for it in arg:
                    if isinstance(it, bytes):
                        pieces.append(font.decode(it) if font else it.decode("latin-1"))
                    elif isinstance(it, (int, float)) and it <= -150:
                        pieces.append(" ")
                text = "".join(pieces)
            else:
                text = font.decode(arg) if font else arg.decode("latin-1")
            m = _mul(tm, ctm)
            runs.append(Run(round(m[4], 2), round(m[5], 2), round(size * abs(m[3]) if m[3] else size * abs(m[1]), 2), text))
            # Advance roughly, so that later Td moves stay relative to the right place is not needed: every run keeps
            # its own start, and Td is relative to the line start (tlm), not to the end of the shown text.
        operands = []
    return runs


def pages(data):
    pdf = Pdf(data)
    return [page_runs(pdf, p, res) for p, res in pdf.pages()]
