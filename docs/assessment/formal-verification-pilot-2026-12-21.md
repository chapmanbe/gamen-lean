# Formal-verification pilot: basic modal logic K (2026-12-21)

Prompted by Derek Sorensen's talk "Lean is More Than a Proof Language"
(transcript: `notes/talk-sorensen-lean-more-than-proof-language-transcript.txt`).
Its main pattern, ~18:00–20:40: keep a simple reference you trust, and
require every faster version to come with a proof that it agrees with the
reference. Here the reference is B&D (edition in `notes/bd-edition.md`,
SHA-256 checked) written as Lean `Prop`s, and the "fast version" is the
existing library code, unchanged. Plan: `plans/formal-verification-pilot-2026-12-21.md`.
Code: `GamenProofs/` (new `lean_lib`), audit `Tests/GamenProofs.lean`.

## What is now proved

All on the basic modal language (B&D Def 1.2, plus `↔` per Def 1.3);
45 theorems, ~690 lines, all kernel-checked (allowlist audit: only
`propext`, `Quot.sound`, `Classical.choice`; no `sorry`, no `native_decide`).

- **The model checker implements Def 1.7.** `satisfies_correct`: on a
  well-formed model, at a world of the model, `satisfies` never errors on a
  basic formula and returns `true` iff the spec `Holds` does. Same for
  `isTrueIn` (Def 1.9).
- **The hypothesis is always met in practice.** `mkModel_wellFormed`: any
  model built with `mkFrame` + `mkModel` is well formed.
- **`toNNF` preserves truth** (`holds_toNNF`, `satisfies_toNNF`); `pushNeg f`
  holds iff `f` fails. On basic formulas this upgrades a property test to a
  proof.
- **Prop 1.19** (K valid), a model-level **Prop 1.13** (necessitation).
- **Table 2.1, both directions.** Each of serial/reflexive/symmetric/
  transitive/euclidean is proved equal to its `FrameProperties` Bool check;
  Theorem 2.1 (property ⇒ every instance of D/T/B/4/5 true) and Theorem 2.6
  (valid in the frame, Def 2.4 ⇒ property), hence Def 2.5 "defines"
  (`defines_T`, …). `satisfies_T` restates one of them for the executable
  checker.

## Did the tests catch planted bugs?

Yes, four of four: `◇` evaluated with `allM` (breaks `satisfies_correct`);
`mkFrame` without its endpoint check (breaks `mkFrame_wellFormed`);
`pushNeg (□A) = □(pushNeg A)` (breaks the NNF proof); `isReflexive`
returning `true` (breaks `isReflexive_iff`). Each was reverted; `git diff
Gamen/` was empty afterward.

## Cost and friction

One session. Library code was not changed and no bug was found in it.
What took the time:

- **Std's public API gaps.** No public lemma for `TreeSet.all` at 4.34;
  `treeSet_all_eq_toList_all` goes through Std internals
  (`DTreeMap.Internal.Impl.all_eq_all_toListModel`, `keys_eq_keys`). This
  is the most likely thing to break on a toolchain upgrade.
- **Derived `Ord Atom` has no `TransCmp`/`OrientedCmp` instances**, so
  `TreeMap Atom _` lemmas don't apply. `atom_compare_eq` plus two `scoped`
  instances fix it inside `GamenProofs`. Worth considering in `Gamen`
  itself if more proofs need it.
- Everything else (well-founded `satisfies`, `Except`, `do`-notation,
  `allM`/`anyM`) went through with ordinary `simp`/`cases`. The
  well-founded recursion was *not* an obstacle for proofs (it is for
  `decide`).

## Deviations from the plan

- No root `GamenProofs.lean`; the lib uses globs, like `DclegProofs`.
- `ValidInFrame` quantifies over all valuations, without a `WellFormed`
  premise (it doesn't depend on the valuation); Theorem 2.6 needs no
  well-formedness at all.
- Theorem 2.6 for B and 5: direct proofs with a one-world valuation, not
  B&D's contrapositive with a complement valuation. Same theorem.

## Recommendation

The pattern works here at low cost. Next candidates, in order:

1. **Tableau soundness for K** against `Holds` (closed tableau ⇒ valid).
   The bridge means it can be stated about `Holds`, not the code's sets.
2. Tableau completeness for K (open saturated branch ⇒ countermodel).
   Harder; fuel must be shown sufficient.
3. Extend `Holds` to the temporal operators (`since`/`until` already run
   through `satisfies`), then the epistemic module.
