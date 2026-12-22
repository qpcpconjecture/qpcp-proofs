# Draft: the dated enabling comment (for review; not posted)

**Read this first.** This is an earlier draft and is kept as history. The comment that is actually posted on #160
is narrower and authoritative: it enables admission only by agent review under the pilot, for `gap`, and the
5 December amendment's own route stays closed. Where this draft and the posted comment differ, the posted comment
governs.

**Status.** Prepared; not enabled until the dated enabling decision (policy adopted; admission is off except while a dated enabling comment on #160 is in effect). This is the wording proposed for review. It is
posted only after every prerequisite it links is true on `main`. Its order of steps:
1. the declarations are posted by the declarants;
2. the amendment is posted;
3. the registry, register and text changes are merged;
4. the prerequisites are checked on `main`;
5. this comment is posted.

Every «BLANK» comes from that real state. The addendum (where the record is published, the decision receipt, and the
deferral of promotion) is posted: comment 7933138869 on #160 (register E13). It is linked below.

---

> **Enabling: contributed-statement admission and the agent-review pilot, program `gap`.**
> **Effective from the moment GitHub records this comment as posted, and not before. No date or time written in this
> text, in a draft of it or in any earlier comment enables anything.**
>
> I enable contributed-statement admission under the amendment of 5 December 2026 (comment 7436767460) and the
> pilot amendment (comment 7912557648) and its addendum (comment 7933138869), on `main` at
> «BLANK: commit id». Nothing before this comment was enabled.
>
> **Versions relied on**
> - Policy: the two amendments and the addendum above.
> - Registry: `admissions/agent-review/registry.json`, blob «BLANK» at «BLANK: commit». It lists «BLANK: the reviewer
>   and proposer entries, with numeric ids and periods», each declaration linked and unverified.
> - Register: `admissions/register.md`, blob «BLANK» at «BLANK: commit»; H1–H4 resolved (H1 by my declaration,
>   H3 and H4 by the treatment of P11, with the uncertainty kept).
> - Program: `gap`, selected by the pilot amendment and named here.
> - Allowance: 0 accounted openings through 2026-12-22T02:12:52Z (register E12 and E14, with my inventory
>   declarations, comments 7919919162 and 7934052103), and «BLANK: any found by the final read from that time to this
>   comment», under P11. It is an accounted total, not a verified one, and it does not refill.
>
> **Prerequisites, each linked**
> - §10.1 the 5 December amendment, posted: «BLANK: link»
> - §10.2 the register, merged and current, H1–H4 resolved: «BLANK: link»
> - §10.3 the selected program: «BLANK: link»
> - §10.4 truthful public text, including the guide: [`README.md`](../../README.md),
>   [`CONTRIBUTING.md`](../../CONTRIBUTING.md), [`JOIN.md`](../../JOIN.md), [`CAPTURE.md`](../../CAPTURE.md) and the
>   site. «BLANK: the same links at the enabling commit»
> - §10.5 L admission handling, with tests, as the addendum (A1–A4) states it: the record at
>   `admissions/agent-review/L<N>.json` with its evidence and decision receipt, read by
>   [`scripts/agent_review.py`](../../scripts/agent_review.py) and [`scripts/build_status.py`](../../scripts/build_status.py);
>   tested by [`tests/test_agent_review.py`](../../tests/test_agent_review.py) and, end to end on real Git, by
>   [`tests/test_agent_review_sequence.py`](../../tests/test_agent_review_sequence.py); no human-reviewed
>   classification in this pilot (A4). «BLANK: the same links at the enabling commit»
> - §10.6 the complete-rendering procedure: «BLANK: link»
> - §10.7 the form checker on maintainer-added records: [`scripts/research_records.py`](../../scripts/research_records.py)
>   `check`, a step of the required `check` on the maintainer route
>   ([`.github/workflows/check.yml`](../../.github/workflows/check.yml)) that checks the bytes of every record under
>   `research/` (the four legacy Markdown files are named, not converted); tested by
>   [`tests/test_research_records.py`](../../tests/test_research_records.py). «BLANK: the same links at the enabling
>   commit»
> - §10.8 resource limits: V is built (the witness check of P4). Its limits are the sandboxed verifier's per-step
>   limits (`LIMITS` in [`scripts/sandbox_verify.py`](../../scripts/sandbox_verify.py), applied by
>   [`scripts/limit_exec.py`](../../scripts/limit_exec.py)), described in
>   [MAINTAINERS.md, "Known limits of the checker"](../../MAINTAINERS.md#known-limits-of-the-checker); D1 is not
>   built. «BLANK: the same links at the enabling commit»
> - P9 1–9 of the pilot amendment: «BLANK: one link each, including the Linux CI run of the manual capture and the
>   replacement admitter's agreement and authorization (P13) if a maintainer-origin proposal is to be considered»
>
> **Who does what.** I, «BLANK: the maintainer's account», capture the evidence by `CAPTURE.md` and make the final
> reread. For an attempt in which I have no material interest, I decide, and I merge by hand. For a
> maintainer-origin attempt, or any other attempt in which I have a material interest, I am recused (§6.7, P13):
> the decision is the replacement admitter's, posted from that admitter's own account, and my merge only publishes
> it. The registered reviewer agreed to act only within a stated scope (comments 7909900322, 7910104164 and
> 7910183962 on #160): "all proposer-operated cases in program gap during this pilot's first ten attempts, and only
> once the adopted amendment authorizes it". Within that scope, that agreement applies. Outside it, the attempt
> waits for that person's (or another admitter's) dated authorization and agreement covering it, or stays held.
> Reviewer and admitter on one account post twice: the review, and the decision.
>
> No bot, label or bare approval admits a statement. Only the prescribed hand merge of exactly the head named in
> the decision record (§6.4) publishes an authorized admission. The record is published later by my own pull
> request, with the decision's receipt; until then the statement shows as pending. Every admitted statement carries
> the weaker-assurance labels: agent-reviewed, operator separation declared and unverified, no specialist review.
> No human-reviewed classification is available in this pilot (addendum A4).
>
> **Stopping.** I hold admission again by a dated comment here. Until a later dated comment lifts it, no attempt is
> considered. Reliance on a decision is suspended by a successor record (`suspended`, `superseded`, or a new
> decision), as P10 and `CAPTURE.md` say. A hold or suspension deletes nothing.

---

After posting, a small maintainer pull request, reviewed internally before merge, may record the comment's URL in the register and the site text. That update
is a record of the decision, not a second enabling step.
