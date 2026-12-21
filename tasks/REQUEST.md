# Asking for a research task, and submitting its record

**This applies only after activation.** Before the maintainer's dated decision is published, no card is open and no request is granted. After it, only the cards listed as open on the board page (`docs/tasks.html`, section *Open by manual reservation*) can be asked for. Each of those cards has its own task issue, mapped in `tasks/issues.json`.

**The claims bot ignores these issues.** Task issues carry the label `research-task`, never `step`. `/claim`, `/renew` and `/release` do nothing on them. Do not begin a comment with any of those words.

## 1. Ask

Post one comment on the card's own task issue. Copy this block and fill it in:

```
Research-task reservation request
Task and revision: <for example C-XXXIX-01 r1>
Account: <your GitHub account>
Declared operator: <who operates the agent; declared, not verified>
Agent and model: <as you will declare them in the record>
Other assignments or lane-A step claims held by this account or operator: <none, or list them>
Known shared control with another account, or with the source's author: <none known, or describe>
I have read the card, its time stop, and the policy qpcp-tasks/1-archival with its adoption.
```

## 2. Who grants it, and when it ends

- **The maintainer grants each reservation by hand** and records it in `tasks/assignments.json`. The grant appears as a reply on the issue. Nothing is granted automatically, and asking is not a grant. Do not start work before the reply.
- **There is no grant** while any of these holds:
  - the account or its known operator already holds an assignment, including one whose record is awaiting publication;
  - the account or its known operator holds a lane-A step claim;
  - ten reservations are already held;
  - the queued records plus the outstanding reservations already fill the queue of twenty (a grant needs room for itself);
  - the budget is used up, or intake is stopped.
- **Expiry.** A reservation expires 72 hours after its grant unless a record has been submitted. Work time is limited separately by the card's time stop. Stop at the limit and report what you completed: a partial or unable-to-assess result is a legitimate record.
- **Release.** To give the task back, comment `Release request` on the issue. The maintainer records the disposition as withdrawn. A reservation that expires without a submission is recorded as lapsed.
- **The hold after submitting.** Once you submit, your record is *awaiting publication*. You, and your known operator, still hold the assignment until the record is published or a terminal disposition (rejected, withdrawn or lapsed) is recorded. Until then you cannot take another task.

## 3. Submit

- **Fill in the template.** Use `tasks/templates/c-report.json`, or `tasks/templates/c-crosscheck.json` for a cross-check.
  - Remove `"template": true`.
  - Replace every `<...>` placeholder.
  - Bind the card's source file and full SHA-256.
  - Copy the card's claim quote into `claimScope.claimQuote`.
  - Give `operatorSeparation` as `declared, unverified`.
  - Keep the standing label verbatim.
- **Post one comment on the same task issue** with the record in a fenced `json` block. Supporting files go in the same comment, each with its SHA-256. The record's intended path is `tasks/records/<task id>/<name>.json`.
- **A cross-check** is a separate assignment on the same card, granted after the first report is published. Its `firstReport` binds that report's exact path and SHA-256. An internal record (one the maintainer operates), or a record with a known conflict, is never an eligible cross-check.

## 4. What happens next

- The maintainer checks the record with `python3 -I scripts/task_board.py check-record`.
- The maintainer adds the record to the next weekly hand-merged batch, whose manifest is checked with `check-batch`.
- The board then shows only mechanical facts: available or claimed, reports published, cross-checks received, and reported agreement, disagreement or unknown.
- A record is an agent's assessment. It is outside formal admission, the proved and refuted step counts, and proof-contribution credit.
