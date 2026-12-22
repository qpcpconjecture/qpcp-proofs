# Capturing the evidence for an agent-reviewed statement (pilot: policy adopted)

**Status.** Prepared; not enabled until the dated enabling decision. The agent-reviewed statement pilot: policy adopted; admission is off except while a dated enabling comment on #160 is in effect.
- the registry `admissions/agent-review/registry.json` lists the declared reviewer and proposer, and its `policy` is the
  adopted amendment (comment 7912557648 on #160);
- when this file was last revised, no admission record existed, no enabling decision had been posted, and admission
  of contributed statements was off;
- whether admission is on is decided by the maintainer's latest dated enabling or hold comment on #160; posting one changes neither this file nor the status feed.

This checklist says how the maintainer captures the evidence a review record binds, once the pilot is enabled. `scripts/agent_review.py validate` checks what was captured: digests, Git bindings, the review-time registry and the completeness of the rendering. It cannot check where the bytes came from. The capture is what establishes provenance.

**What a valid record rests on.** The evidence captured here, and the maintainer's recorded final reread. It is not a continuous check of current GitHub state. Offline data cannot see a later dismissal by itself, so when the maintainer learns that a review was dismissed or withdrawn, or that someone is no longer eligible, a successor record says so (`suspended`, `superseded`, or a new decision).

**Maintainer-origin proposals use a manual capture.** The `check` run prepares the statement preview only for an outside pull request. A maintainer-origin record is assessed only when it binds a manual capture, made as described in "Maintainer-origin proposals: the manual capture" below; without one, `agent_review.py` holds it and says so. No second-account workaround is used. This route is prepared; not enabled until the dated enabling decision. Locally it has been tested only with a stand-in verifier. A read-only CI step (`tests/capture_linux_e2e.py`, in the `attack-tests` job) runs the runner, the capture and the assessor end to end on Linux with the real sandboxed verifier; a synthetic Linux run of that step passed through CI (run 50930636242, job 157222180617, with a synthetic statement, policy and reviewer); no actual proposal has gone through it yet.

## The five steps

1. **Identity, read by the maintainer.**
   - Record:
     - the repository;
     - the pull request number;
     - the exact head and base commits;
     - the main commit observed;
     - the policy in force;
     - the review-time registry: its blob, plus the main commit that supplied it, which becomes the record's `registryVersion` and `registryCommit`.
   - Retrieve all of this with the maintainer's own read access, through the API or a clone.
   - Never adopt an archive or JSON receipt supplied by the proposer as authoritative, even if its hash matches.
2. **The exact run, attempt and artifact.**
   - Identify:
     - the trusted workflow and checker revision;
     - the exact `check` run and attempt, and the required job's result;
     - the artifact id of `statement-preview`.
   - Keep the API's description of the artifact (its id, digest, workflow run and head SHA) and fetch the bytes of that artifact, not of another one with the same name.
   - Compare the digest, and the artifact's pull request and head association. Establish which attempt produced the artifact; do not infer it from a green run or from the artifact's name.
3. **Retain the full evidence.**
   - **The complete trusted rendering.** Its `preview.json` must say `"complete": true`. A preview over the supported limit, or one that cannot be confirmed complete, is for display only, and admission is held.
   - **The witness.** What was run, on which inputs, with their hashes, how it ended and what it reported, plus whatever of its log helps a later reader. When the maintainer ran the witness locally, also note the trusted commit it ran on and the exact command.
   - **The approval receipt.**
   - **The substantive case** is `assessed`, `unknown` or `not-applicable`. A kernel-checked substantive instance is not available in this pilot.
   - Record who captured the evidence and when, and bind every retained file by digest in the record's evidence folder. Never retain a credential.
4. **The final reread, immediately before the decision.**
   - Fetch the approving review again, by its id.
   - Re-read the pull request's current head, the reviewer's and the proposer's eligibility, and any holds or disputes.
   - Compare the reviewer's numeric id, the approval state, the commit and the body digest with the captured receipt.
   - Record the reread (`reread.at`, `reread.note`). The decision instant follows it.
5. **Missing or contradictory evidence holds.**
   - If a required item is absent, cannot be read, or disagrees with another, admission waits.
   - A changed bound input (the statement, PROGRAM, PLAIN, a maintainer module, the toolchain or the manifest) needs a new decision.
   - Keep the captured evidence and the predecessor records beyond ordinary CI artifact retention. When CI has already deleted an artifact, record that, and do not present the saved copy as a new download.
   - When a review is later dismissed or withdrawn, or a party stops being eligible, add a dated successor record without delay.

## After the merge: the decision receipt (the pilot's addendum)

The pilot's addendum ([comment 7933138869 on #160](https://github.com/qpcpconjecture/qpcp-proofs/issues/160#issuecomment-7933138869),
effective 2026-12-22T01:32:38Z, register E13; A1–A2) changes only where the record is published
and what it binds. It adds no sixth evidence step: the five steps above still end with the final reread, and the
decision follows it. Between the decision and the merge there is one check, "Before the hand merge" below.
- **The decision.** It is posted on the pull request, before the merge, from the decider's own account. Below its
  reasons it carries the binding block, each line exactly once, each value exactly the record's (full ids, no
  abbreviation):

  ```
  Attempt: A<k>
  Head: <40-character commit id>
  Statement blob: <40-character blob id>
  Base: <40-character commit id>
  Policy: <policy URL>
  ```

  **The `Policy:` value is fixed.** Write exactly `https://github.com/qpcpconjecture/qpcp-proofs/issues/160#issuecomment-7912557648`, the pilot amendment, which is
  what the registry's `policy` names. Write it also when the decision relies on the addendum: the addendum
  amends that amendment and is not a `Policy:` value. Any other text on that line (the addendum's URL, a
  shortened link) makes the record invalid.

  A reviewer who is also the replacement admitter posts it
  separately from the review. The merge is of exactly the head the decision names.
- **The record, later.** The maintainer's own later pull request publishes `admissions/agent-review/L<N>.json`, with
  its evidence folder `evidence/<record id>/`. Until it merges, the statement shows as pending / unclassified.
- **The receipt.** As soon as the decision is posted, before the merge, capture the decision comment's API object,
  read with the maintainer's own access (`GET /repos/<owner>/<repo>/issues/comments/<id>`). Retain it as `decision.json`, and bind it in the
  record's `admission`: the decider (id and login), the authority (`maintainer` or `replacement-admitter`), the
  authorization's link, the conflict disposition, and the comment's id, URL, posting time, body digest and receipt
  digest. The record's `decided` is the comment's posting time.
- **Before the hand merge: validate on a scratch tree.** A wrong value in the decision cannot be repaired after the
  merge, so check the record first.
  1. Clone main, as it is now, into a new scratch folder.
  2. Fetch the pull request head (`git fetch origin pull/<n>/head`) and confirm it is the decision's `Head:`.
  3. Merge exactly that head locally with `git merge --no-ff`. This trial merge is never pushed.
  4. Write the record, `admissions/agent-review/L<N>.json`, beside the evidence folder (with `decision.json` in it),
     exactly as the later pull request will publish them.
  5. Run `python3 -I scripts/agent_review.py validate L<N> --root <scratch folder>`.
  6. Merge by hand only if it prints `STATE: valid`. Otherwise do not merge: the attempt holds. If the decision
     itself is wrong, the decider posts a new decision before any merge, and steps 1–5 are repeated.
  7. Merge only with the head pinned to the decision's `Head:`, so that a later push to the pull request cannot be
     merged in its place: `gh pr merge <number> --merge --match-head-commit <Head>`. Then confirm that `<Head>` is the
     merge commit's second parent (`git rev-parse <merge commit>^2`). If it is not, stop and record that: the
     decision does not cover what was merged.
  8. Delete the scratch folder. Keep the record and its evidence for the later pull request.
- **Three manual checks for every admission, recorded in the record's pull request.** `agent_review.py` does not
  make these checks, so the maintainer makes them and writes down the values compared: checks 1 and 3 before the
  hand merge, and check 2 after it.
  1. **Decider id.** In the decision receipt, `user.id` is an authorized decider: for a maintainer-origin attempt,
     today, the replacement admitter, account id 84180901 (P13). It equals the record's `admission.decider`.
  2. **Decision before merge** (after the merge). The decision's `created_at` is earlier than both the committer time of the merge
     commit and the pull request's `merged_at`.
  3. **Attempt id new and next.** The record's `attempt` is not used by any earlier record or register entry, and
     it equals the register's accounted count plus one.
- **What `agent_review.py` does with it.**
  - It holds a record without the receipt.
  - It refuses as invalid:
    - a receipt from another author, another pull request or an edited comment;
    - a binding line that is missing, appears twice, or differs from the record's value (for example A10 for
      A1, or a head with an extra character);
    - an approval offered as the decision;
    - the proposer's account as decider, or the reviewer's account deciding as the maintainer;
    - a maintainer-origin attempt decided under the maintainer's authority (P13).
  - It does not check authority, recusal or the reread. Those stay your checks, as recorded.

## Maintainer-origin proposals: the manual capture

Prepared; not enabled until the dated enabling decision. A maintainer-origin proposal replaces step 2's artifact, and only that, with a manual capture. Every other step stays: the pull request still needs its ordinary `check` run (its run and attempt go in the record's `checker`), the approval receipt, the final reread and the decision.

1. **A fresh, disposable Linux workspace with bubblewrap.** Clone the repository anew and check out exactly the pull request's base, a commit on main. That commit's `scripts/` is the checker. Fetch the pull request head as objects only (`git fetch origin pull/<n>/head`) and confirm it is the head you recorded. Do not check it out. Keep repository credentials out of the workspace: the clone needs none, and the runner gives each verification step an environment with no credential. Install the pinned toolchain and the Mathlib cache in the clone as CI does (`scripts/install_elan.sh`, then `lake exe cache get`).
2. **The work root and the toolchain.** Each capture gets fresh folders of its own (mode 0700) under a work root: `--work-root <folder>`, or by default `$RUNNER_TEMP/qpcp-capture` in CI, else `$XDG_CACHE_HOME/qpcp-capture` or `~/.cache/qpcp-capture` (created private if absent). The runner refuses a work root under `/tmp` (the sandbox replaces `/tmp`, so the verifier refuses work there), inside the trusted checkout, behind a symbolic link, owned by someone else or writable by others. The retained logs carry the work paths, so choose a root whose path names no person before a capture is published. Each verifier step gets `PATH=<the pinned toolchain's bin>:/usr/bin:/bin`, where the bin folder is elan's folder for the base's `lean-toolchain` (`<elan home>/toolchains/leanprover--lean4---vX.Y.Z/bin`, the elan home being `--elan-home`, `$ELAN_HOME` or `~/.elan`), and a fresh `HOME`; nothing else from the operator's environment.
3. **Run the runner.** `python3 -I scripts/maintainer_capture.py plan ...` checks the inputs without running anything; then `python3 -I scripts/maintainer_capture.py capture --pr <n> --head <H> --base <B> --ident L<N> --witness <file> --operator <declared operator> --out <new folder> --capture-id MC-L<N>-<k>`. It refuses unless the head differs from the base by exactly one added file, `QPCP/Lemmas/L<N>.lean`, which must be a regular-file blob (Git mode 100644: a symbolic link, an executable, a submodule or any other mode is refused) of at most 200,000 bytes of UTF-8. It stages only that blob's bytes and the witness, which is a separate untrusted input, and runs the existing sandboxed verifier (`sandbox_verify.py contribution lemma`, then `sandbox_verify.py witness`). Nothing from the head runs: no script, workflow or dependency change.
4. **What it writes.** `capture.json` (schema `qpcp-agent-review-manual-capture/2`): the capture id, operator and time; the repository, pull request, head and base; the trusted revision, its scripts tree, the toolchain and Mathlib; the Python version; the staged file's path, mode, blob and SHA-256; the witness digests; each step's command line (written against the named roots `{python}`, `{checker}` and `{stage}`, never a host path), integer exit status, verdict line and output digests; the verifier's own rendering with its completeness; the witness result's digest; and `"ci": null`, because local execution metadata is kept apart from CI metadata. Beside it, the folder retains the bytes behind every digest: `staged/L<N>.lean` and `staged/L<N>.witness.lean`, `steps/statement.stdout`, `steps/statement.stderr`, `steps/witness.stdout`, `steps/witness.stderr`, and `witness.json`, plus the verifier's logs. The rendering is the verifier's, never one written by an agent.
5. **Bind it.** Copy `capture.json`, `witness.json`, `staged/` and `steps/` into the record's evidence folder. In the record, `rendering` is `{"textSha256": ..., "capture": {"kind": "manual-capture", "id": "MC-L<N>-<k>", "digest": <SHA-256 of capture.json>}}` instead of the artifact. The assessor checks that the capture has exactly the schema's fields; that it binds the record's pull request, head, base, statement blob (the only staged file, a regular file, whose retained bytes have that blob and the recorded SHA-256), witness (likewise), checker tree, toolchain and Mathlib; that it records exactly the two steps, in order, each with the one fixed command line of the trusted verifier's operation on the staged inputs, an integer exit status of 0, an `ACCEPTED` verdict that is the last verdict line of its retained output, and well-formed output digests that match the retained output; that the rendering is the record's and complete; and that the capture precedes the final reread.
6. **What holds and what fails.** A missing capture, a missing retained file, or an incomplete rendering, holds. A mismatched head, blob or checker, a changed command or operation, a malformed digest, retained bytes that are not the recorded ones, a substituted rendering, a failed witness or a non-zero or non-integer exit status is invalid. A well-formed capture is still the capturing operator's account of a local run: the checks make a self-contradictory or incomplete capture fail, not a fabricated one detectable. The reviewer must still be effective in the registry and declare an operator who is not the maintainer, with no recorded shared control. Running the capture is something the maintainer may do; that is declared provenance, not independent review. A record with a CI artifact keeps its meaning unchanged, and an outside proposal never uses this variant.

## Example capture receipt (invented fixture values; not a real account, run or pull request)

```json
{
  "capture": "qpcp-agent-review-capture/1",
  "capturedBy": "the maintainer (own read access)",
  "capturedAt": "2026-12-20T05:00:00Z",
  "repository": "example-org/example-repo",
  "pr": 4242,
  "head": "1111111111111111111111111111111111111111",
  "base": "2222222222222222222222222222222222222222",
  "observedMain": "2222222222222222222222222222222222222222",
  "policyVersion": "https://example.invalid/pilot-amendment",
  "registryVersion": "<blob id of admissions/agent-review/registry.json at registryCommit>",
  "registryCommit": "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee",
  "checkRun": {"id": 123456, "attempt": 1, "workflowPath": ".github/workflows/check.yml",
               "headSha": "1111111111111111111111111111111111111111", "requiredJob": "check", "conclusion": "success"},
  "artifact": {"name": "statement-preview", "id": 98765, "digest": "sha256:<as reported by the artifact API>",
               "downloadedSha256": "<SHA-256 of the downloaded bytes; equal to the digest>", "apiResponseSha256": "<SHA-256 of the saved metadata>"},
  "rendering": {"complete": true, "characters": 70, "textSha256": "<SHA-256 of preview.json's text>"},
  "witness": {"resultSha256": "<SHA-256 of result/witness.json>", "verdict": "ACCEPTED", "exitStatus": 0,
              "checkout": "<the trusted commit the witness ran on>", "invocation": "python3 -I scripts/sandbox_verify.py witness L900901 <file>"},
  "substantive": "unknown",
  "approval": {"reviewId": 777, "reviewerGithubId": 9000001, "state": "APPROVED", "commitId": "1111111111111111111111111111111111111111",
               "bodySha256": "<SHA-256 of the review body>", "receiptSha256": "<SHA-256 of the saved review object>"},
  "finalReread": {"at": "2026-12-20T06:00:00Z", "reviewRefetched": true, "headUnchanged": true,
                  "eligibilityRechecked": true, "holdsOrDisputes": "none", "note": "Re-fetched review 777; head, eligibility and holds unchanged."},
  "evidenceFolder": "admissions/agent-review/evidence/AR-L900901-1/",
  "missingOrContradictory": []
}
```
