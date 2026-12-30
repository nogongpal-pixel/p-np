# P versus NP research workspace

## Mission

Investigate the standard uniform decision problem over finite binary strings.
A separation needs one NP language outside deterministic polynomial time.
NP outside P/poly would suffice and is a stronger goal. Keep a useful restricted
theorem, checked obstruction or counterexample when a route stalls.
Work on lower bounds. Preserve the distinction between algorithmic uniformity,
circuit size, depth, monotonicity, negation budget, proofs and experiments.
Do not present an attempt as a resolution.

## Start and resume

1. Read [the single live checkpoint](MEMORY.md) and run `git status --short --branch`.
   Verify the branch and the project remote before synchronizing. Respect uncommitted work.
2. Run `python tools/skills.py check`. A fresh clone can restore the pinned skills
   using [the installation instructions](harness/README.md). Open the applicable
   `.agents/skills/<directory>/SKILL.md` and its referenced files on demand.
3. Run `python -B .agents/skills/research-state/scripts/research_state.py --root . handoff --goal P_NE_NP --check`.
   Read the relevant primary artifacts, including reviews and failed implications,
   via [the route index](research/INDEX.md). Check global issues before relying on a claim.
4. Follow the user's current scope. Write user-facing summaries in Korean unless asked
   otherwise. Use precise mathematical notation in technical notes.

## Evidence and memory

- Use `research-program` for route selection and `research-attempt` for an individual
  argument. Check exact versions with `literature-check`. Use `proof-audit`,
  `computation-audit`, `lean-proof` and `verification-loop` where applicable.
  The other installed skills are available for matching tasks. Installation grants
  no permission to run hooks, launch services or send content to third parties.
- Definitions and primary arguments take precedence on mathematical questions.
  The append-only `.mathbox/` journal records claims, references, evidence,
  dependencies, reviews and freshness. The checkpoint and index are navigation.
  A clean ledger establishes file consistency only.
- Separate conjectures, conditional deductions, counterexamples, exact finite checks
  and proved statements. Keep a formal statement's scope and axiom report explicit.
  Mark self-review. Require a fresh adversarial assessment before promoting a major
  claim as independently established. Never infer novelty from a search miss.
- Write durable results under `research/`. Use sortable dates (UTC) and short stable IDs.
  Link each new route record once from the index. Preserve indexed records, numbered
  events and pinned evidence. Check `pin-impact` before changing evidence. Prefer
  new corrections linked to prior versions. Preview journal writes and apply them
  with `--expect-preview`. Store temporary previews in `.work/`.
- Update `MEMORY.md` with only the current evidence, remaining gap and next test.
  Save authorized research milestones as scoped Git commits. Check diffs and test
  before publishing to the designated repo. Never force-push or rewrite history.
  This repo is public. Keep personal information, chats, credentials, machine paths,
  source downloads, caches and installed skill copies out of Git. Cite primary links.
  Recheck [verification instructions](README.md) when code or evidence changes.
