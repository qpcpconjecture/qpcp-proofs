# Adoption of `qpcp-tasks/1-archival`: first lane-C activation

**Status: proposed text, not adopted.** Nothing below is in force until the maintainer publishes a dated decision adopting it. The date and the batch below stay blank until then. They are filled in, together with `tasks/activation.json`, `tasks/issues.json` and the catalogue, in one reviewed change.

**Adopted on:** ____ (left blank until the maintainer's dated decision)

**First batch:** ____ (the first N cards of the ranked list in tasks/activation.json, N at least three, fixed by the dated decision)

**Owner:** the maintainer. This is a role, not a name. The owner grants and records every assignment, runs every check below, can stop intake, and merges each weekly batch by hand.

## 1. What is adopted

The policy `qpcp-tasks/1-archival` is adopted as it stands in `tasks/policy/qpcp-tasks-1-archival.md`. Its exact bytes are bound by SHA-256 in `tasks/activation.json` (`policySha256`).
- The adoption does not edit the policy.
- A later policy version needs its own dated adoption.
- Calibration history, its charges and every allowance already spent stay as they are.

## 2. Scope: lane C only

- **Lane C** opens for the first batch named above and nothing else. Every other card stays **not open**.
- **Lane D** stays **closed** (policy §6).
- **Lane E** is not opened by this adoption. It stays behind its existing stage-0 gate and the remaining idea-note allowance (policy §7).
- Lanes A, B and F, and formal admission, are not affected.

## 3. Operating limits (policy §8, set to these values)

- **One assignment at a time** for each account and for each known operator, counting an assignment whose record is awaiting publication.
  - A known operator is matched from declarations recorded with earlier assignments and records. The match is declared, not verified.
- **Ten** concurrent reservations across the board.
- **Twenty** queued records awaiting a batch.
- **Room in the queue for every reservation.** A grant is refused unless the queued records, plus the outstanding reserved reports, plus the new grant come to at most twenty.
- **No simultaneous lane-A step claim.** An account, or its known operator, that holds a lane-A step claim is not granted a task reservation. A task holder who takes a lane-A claim releases the task reservation first.
- **A reservation expires 72 hours after its grant** unless a record has been submitted.
- **The assignment hold outlasts the work lease.** The hold lasts until the record is published, or until a terminal disposition is recorded (rejected, withdrawn or lapsed). Submitting a record does not free the account or its operator for a second assignment.

## 4. Budget and stop

- **Budget:**
  - at most two assignments for each opened card in this batch: a first report and one cross-check. Every grant counts, including one that lapses or is withdrawn, so two unused grants close a card for this batch;
  - at most four weekly publication batches;
  - at most twenty records in one batch.
- **Stop:** intake stops at the first of these:
  - the assignment budget is used up;
  - the fourth weekly batch is published;
  - the maintainer posts a stop, which is recorded in `tasks/activation.json` (`stop.stopped`).

  After a stop, no reservation is granted. Holds already granted run to publication or to a recorded terminal disposition.

## 5. Before each grant

The maintainer grants a reservation only after a complete read of:
- the existing lane-A step claims;
- the task assignments in `tasks/assignments.json`;
- any known shared control;
- the reservation and queue limits;
- the budget, and whether intake is stopped.

An incomplete read means no grant. `python3 -I scripts/task_board.py check-grant` makes the mechanical part of this check.

## 6. Before publication

Each record and each weekly batch is checked with `check-record` and `check-batch`. The checks cover:
- the completed template;
- the task and source bindings;
- the author and provenance;
- the paths and hashes;
- the `research-task` label.

A cross-check names the first report it re-examines by that report's exact path and hash. Eligibility is computed from the record and is never entered by hand. An internal or conflicted cross-check never counts as eligible. A disagreement stays visible and is never counted as a vote.

## 7. Issues and label

- Task issues carry the label `research-task`, never `step`. The claims bot ignores them, and `/claim` does not apply.
- `tasks/issues.json` is the only mapping from a task (id and revision) to its issue.
- Only the opened cards get issues. They are created from `tasks/issue-text/` and stay headed **not open, pending activation** until this adoption's dated decision is published.
