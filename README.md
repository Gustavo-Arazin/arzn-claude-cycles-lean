# arzn-claude-cycles-lean

**Status: closed and archived on 2026-12-19. No further development.**

Lean 4 formalization work on the even case of the problem in Donald Knuth's note
[*Claude's Cycles*](https://www-cs-faculty.stanford.edu/~knuth/papers/claude-cycles.pdf):
decompose the arcs of the directed torus on (Z/mZ)^3 into three directed Hamiltonian cycles.
The work ran from 2026-03-16 to 2026-04-23 and targeted the closed-form rule for even m >= 8
proved in [*A proof for the even closed-form rule in Claude's Cycles*](https://cs.stanford.edu/~knuth/even_closed_form_proof_final.pdf).

## Build status at closure

`main` does **not** build. The last three commits of the working history (2026-04-22 and
2026-04-23, ending at `aea5e40`) fail `lake build` in
`EvenRuleTrivialBranchTrackingColor0ModCore.lean` (unknown identifiers and unsolved goals);
this was re-checked by CI on 2026-12-19. The last commit that passed CI is `cac8c5d`
(2026-04-22). The theorems named `*_final` in that file are therefore **not** proved.

## What is machine-checked (at `cac8c5d`)

- A construction-agnostic scaffold: torus model, local rules, successor maps, fibers,
  m-step return map, and a reduction from return-orbit coverage on the fiber F_0 plus a
  residual normal form to global reachability (`StrongReduction.lean`).
- The even closed-form rule as a Lean function, its exceptional fibers and residual support.
- Residual witnesses for the trivial fibers (s <= m-3) and for the exceptional fiber F_{m-2}.
- Completion targets and the residual normal form only **conditionally** on the witnesses
  for the last fiber F_{m-1}, which were not closed.

## What it does not contain

The formalization is **incomplete**. It does not prove:

- the residual normal form of the even rule (open at the fiber F_{m-1});
- that the return map of the even rule on F_0 is a single cycle (the hypothesis
  `ReturnOrbitCoversFiberZero` is never discharged) — the core of the even-case proof;
- bijectivity of the three successor maps of the even rule;
- `IsHamiltonian` for any colour, or the decomposition theorem itself;
- the cases m = 4 and m = 6.

Do not cite this repository as a proof of the even case.

## Why it was closed

The problem has since been settled and formalized by others. For complete results, use:

- Knuth, *Claude's Cycles*, revision of 14 April 2026 (even case recorded as resolved):
  https://www-cs-faculty.stanford.edu/~knuth/papers/claude-cycles.pdf
- Kim Morrison, Lean formalization of the odd case: https://github.com/kim-em/KnuthClaudeLean
- SangHyun Park, *Hamilton decompositions of the directed 3-torus: a return-map and odometer view*
  (all m >= 3, with Lean 4 formalization): https://arxiv.org/abs/2603.24708 ,
  https://github.com/aria1th/Torus-Hamilton-Decomposition
- SangHyun Park, *Hamilton decompositions of equal-side directed tori* (all d >= 2, m >= 3):
  https://arxiv.org/abs/2605.04734
- Eonwoo Yoo, Lean formalization of the m = 2 obstruction and the even construction:
  https://github.com/yooeonwoo/claudes-cycles-even-lean
  (registry entry: https://data.palomar-registry.org/entries/PALOMAR-2026-11-29-000139-v1.json)
- Keston Aquino-Michaels, *Completing Claude's Cycles*: https://github.com/no-way-labs/residue

## Layout

- `ClaudeCyclesARZN_Lean_M0/` — the Lean project (toolchain `leanprover/lean4:v4.27.0`,
  Mathlib `v4.27.0`); build notes in its own README.
- `spec/` — the source-locked even rule and the table for the layer s = m-2.
- `PROJECT_STATE.md` — last working checkpoint (2026-04-23), kept for provenance.
