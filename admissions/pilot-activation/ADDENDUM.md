# The addendum to the pilot amendment: the reviewed draft (posted as comment 7933138869 on #160)

**Adopted text.** The maintainer posted A1–A4 below as [comment 7933138869 on #160](https://github.com/qpcpconjecture/qpcp-proofs/issues/160#issuecomment-7933138869) (author id 40625465,
created 2026-12-22T01:32:38Z, not edited when captured; text SHA-256 `9022a806f7220d6a30b2aa35c9582fbb716400da446ce568c8250b2363ec457e`, 5,097 bytes; register E13). It
is dated 22 December 2026 and effective from its own posting time, 2026-12-22T01:32:38Z, governing later events only.
The comment is the adopted text. This file is kept as the reviewed draft it was posted from. The posted text is the
quoted block below with its quote markers removed and the posting date filled in; no other difference.

**Status.** Prepared; not enabled until the dated enabling decision (policy adopted; admission is off except while a dated enabling comment on #160 is in effect). Posting the addendum enabled nothing: admission still needs the separate dated enabling
comment. The adopted pilot amendment ([comment 7912557648](https://github.com/qpcpconjecture/qpcp-proofs/issues/160#issuecomment-7912557648))
and the 5 December amendment ([comment 7436767460](https://github.com/qpcpconjecture/qpcp-proofs/issues/160#issuecomment-7436767460))
keep their posted text; the addendum changes only the items it names.

What the code and tests on `main` do under the addendum (merged in #357 before it was posted):
- `scripts/agent_review.py` reads and judges `admissions/agent-review/L<N>.json`, with the evidence it binds, including the
  admission decision receipt (record schema `qpcp-agent-review-record/3`);
- `scripts/build_status.py` shows a merged statement with no published record as pending / unclassified;
- `tests/test_agent_review_sequence.py` runs the publication sequence end to end on real Git.

None of that is policy. The posted comment is.

---

> **Addendum to the pilot amendment: where the admission record is published, and promotion (this pilot only).**
> **Dated «BLANK: posting date». Effective from the time this comment is posted; it governs later events only.**
>
> This addendum applies only to the agent-reviewed statement pilot adopted in comment 7912557648 on #160. It builds
> on that amendment and on the 5 December amendment (comment 7436767460), and changes only the items named below.
> It is not retroactive: no earlier record or event changes meaning. Posting it enables nothing.
>
> **A1. The record file (replaces §6.5's file path, for this pilot).**
> - §6.5 says a later maintainer pull request adds `admissions/L<N>.md`, transcribing the decision record. On this
>   pilot, that later maintainer pull request instead publishes `admissions/agent-review/L<N>.json`, with its retained
>   evidence under `admissions/agent-review/evidence/<record id>/`.
> - It is the transcription of the §6 decision already posted on the pull request. It is not a new decision and
>   cannot replace one.
> - Kept unchanged:
>   - the decision record is posted before the merge (§6.1);
>   - the hand merge is of exactly the head the decision names (§6.4);
>   - the record is published later, by its own maintainer pull request;
>   - until it is published, the statement is shown as pending / unclassified, never as reviewed, and that display
>     persists if the follow-up is abandoned (§6.5);
>   - errors are corrected only by a new dated record version, with the earlier version kept in
>     `admissions/agent-review/history/` and shown as superseded (§6.6).
>
> **A2. The decision receipt in the record (adds to P8).**
> - The record schema becomes `qpcp-agent-review-record/3`. It adds `admission`, which binds:
>   - the decider: account id and login;
>   - the authority: the maintainer, or the replacement admitter under P13;
>   - the authorization's link;
>   - the conflict disposition;
>   - the decision comment itself: id, URL, posting time, body digest, and the digest of its captured API object
>     (`decision.json`).
> - The decision comment must be posted on the statement's pull request from the decider's own account, unedited. Its
>   posting time is the record's decision time. It carries a binding block: one line each, `Attempt: `, `Head: `,
>   `Statement blob: `, `Base: ` and `Policy: `, followed by exactly one value. Each value must equal the record's
>   exactly: the attempt id, the full 40-character head, blob and base ids, and the policy URL. A value merely
>   contained in a longer token does not count. The rest of the comment is free text.
> - The decision receipt is captured when the record is published, after CAPTURE.md's five steps, which still end with
>   the final reread.
> - **Missing receipt:** the decision is held.
> - **Never a valid classification:**
>   - another author;
>   - another pull request;
>   - an edited comment;
>   - a binding line that is missing, appears twice, or differs from the record's value;
>   - an approval offered as the decision;
>   - the proposer's account as decider;
>   - the reviewer's account deciding as the maintainer;
>   - a maintainer-origin attempt decided under the maintainer's authority (P13: recusal).
> - **Reviewer and admitter on one account:** a reviewer who is also the replacement admitter posts twice, the review
>   and the decision (P13).
> - **What the receipt does not check:** whether the decider actually holds the authority, the recusal, and the final
>   reread. These stay the maintainer's own checks, as recorded.
>
> **A3. The reader requirement (replaces §10.5's reader of `admissions/L<N>.md`, for this pilot).**
> - The §10.5 reader is the pilot's reader and assessor of `admissions/agent-review/L<N>.json` (`scripts/agent_review.py`,
>   read by `scripts/build_status.py`).
> - Its tests must cover:
>   - the decision posted and the exact head merged with no record (pending);
>   - a repeated build with the follow-up abandoned (still pending);
>   - the later record (classified only with both the eligible approval and the bound decision);
>   - a wrong or missing decision binding;
>   - a correction that keeps its predecessor, labelled superseded;
>   - a suspension.
> - The other §10.5 items stay, as named there: the pending / unclassified display, classification, and the §7
>   exclusion.
>
> **A4. Promotion (defers §10.5's promotion handling, for this pilot).**
> - Until a separately reviewed promotion procedure exists, this pilot gives no contributed statement a
>   human-reviewed classification.
> - §7 stays in force. A statement admitted on this route is never marked human-reviewed by a label, a merge, a
>   decision, a record, or any agent's advice. The exclusion lasts until a separately valid promotion: a review of the
>   exact object by an identified, consenting, qualified person.
> - This is a deferral, not a permanent bar. A later qualified person's review is not erased. It waits for that
>   procedure, which needs its own review before it is used.
>
> Nothing else changes. In particular P1–P13 of the pilot amendment, §3 caps, the register, §5 prerequisites, §6
> otherwise, §7 and §8 govern as posted.

---

**After posting.** The maintainer pull request that recorded the comment (reviewed internally before merge; no review is posted on GitHub) (register E13, this file, `ENABLING.md`, the guide,
`CAPTURE.md`, `MAINTAINERS.md` and the site text) is a record of the addendum, not a second adoption. The enabling
comment links it among the policies relied on.
