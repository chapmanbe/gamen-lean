# K tableau soundness: assessment (2026-12-21)

Plan: `plans/tableau-soundness-k-2026-12-21.md`. Follows the formal
verification pilot (`formal-verification-pilot-2026-12-21.md`).
B&D edition: the pinned Fall 2025 PDF (SHA-256 checked against
`notes/bd-edition.md`).

## What is proved

The executable K prover in `Gamen.Tableau` is sound for the basic modal
language (`Formula.isBasic`):

- `tableauProves_K_sound`: if `tableauProves systemK n ps c` returns
  `.definitely true`, then `c` holds at every world of every model where
  every premise holds (B&D Corollary 6.7).
- `tableauConsistent_K_sound`: if `tableauConsistent systemK n fs` returns
  `.definitely false`, no world of any model makes all of `fs` true.
- `tableauProves_K_entails`: in that case the executable check
  `entails m ps c` returns `.ok true` on every well-formed model
  (Definition 1.23, through the pilot's `satisfies_correct`).
- On the way: Definitions 6.3–6.4 (`Interp`, `SatBranch`), Proposition 6.5
  (`closed_unsat`, plus the `σ T ⊥` closure condition gamen-hs adds),
  each rule of Tables 6.1–6.2, one expansion step (`applyAllRules_K_sound`),
  and Theorem 6.6 (`buildTableau_K_sound`).

These are statements about the code that runs, not about a model of it:
`tableauProves`, `buildTableau.go`, the passes, the rules and the `Branch`
operations are the library definitions, and the proofs unfold them. The
`TreeSet`/`Array` bookkeeping, the `for` loops with early `return`, and the
step budget are all inside the proof. Only `Gamen/Formula.lean` changed
(below); no pass or rule needed rewriting.

103 theorems, about 1,370 lines in `GamenProofs/Order.lean` and
`GamenProofs/Tableau/` (Branch, Rules, Step, Soundness). Every theorem is in
the `#assert_kernel_only` audit in `Tests/GamenProofs.lean` (axioms:
`propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no
`native_decide`).

Planted bugs, each breaking the build:

- the field order of the `rankedBelief` arm of `Formula.cmp` (caught by
  `Tests/FormulaOrder.lean`);
- `diamondFalseRule` adding `σ.n T A` instead of `σ.n F A` (caught by
  `diamondFalseRule_sound`);
- `Branch.childrenOf` without its `isChildOf` filter (caught by
  `mem_childrenOf`, and so by □T and ◇F soundness).

## Invariants the proof needed

Satisfiability alone is not preserved step to step; three invariants had
to be carried along with it (`Inv`):

1. **Coherent.** A `Branch` stores its formulas three times (the
   `formulas` array, the `members` set, the `prefixes` set). Closure and
   the "already present" checks read the sets; satisfiability is about the
   array. The sets must agree with the array.
2. **AllBasic.** Rules see only basic formulas, so the temporal rules in
   the same rule lists never fire.
3. **PrefixClosed.** Every prefix on the branch other than the root has
   its parent on the branch.

The third is the interesting one. **B&D's proof of Theorem 6.6 relies on
it without saying so.** In the □F case (and ◇T), they extend the
interpretation `f` to the new prefix σ.n by sending it to a successor `w`
of `f(σ)`, check the one edge σ → σ.n, and conclude "so f′ is an
interpretation of P(Γ) ∪ {σ.n}". That needs every edge into or out of
σ.n, and the edges out of σ.n are covered only if no child σ.n.k is
already on the branch. "New prefix" (σ.n ∉ P(Γ)) does not say that. It
holds because tableaux only ever create a prefix as a child of a used one,
which is exactly PrefixClosed. The gap is harmless for B&D's tableaux, but
a proof that skipped it would not go through (`interp_extend`).

The prover's `freshPrefix` also needed a real proof: it searches
`size + 1` candidates and falls back to a default if none is free. The
fallback never fires (pigeonhole over the `prefixes` set,
`freshPrefix_not_mem`). Had it fired, it could have returned a prefix
already in use, and □F would be unsound.

## What Task 1 cost

The prover's `TreeSet`s are keyed on `PrefixedFormula`, so every
membership lemma needs `compare` to be a lawful order. `Formula` derived
`Ord`, and Lean implements derived `Ord` on a recursive inductive with an
opaque `partial def`: nothing about it can be proved. This was the one
blocker. With Brian's approval, `deriving Ord` was replaced in
`Gamen/Formula.lean` with a structural `Formula.cmp`, written to give the
same order:

- `Tests/FormulaOrder.lean` re-derives the old instance and checks
  agreement on all 53,361 pairs of depth ≤ 1 and 4,000 random deep pairs;
- `lake test` (1582/1582), `slowtests` (36/36) and `compare.py` were
  unchanged. `compare.py` reported 103 disagreements, exactly the known
  divergence #1, as before.

`Order.lean` (32 theorems) then proves the orders on `Atom`, `Formula`,
`Sign`, `Prefix` and `PrefixedFormula` are lawful. The transitivity proof
for `Formula.cmp` was the slowest to check: `solve_by_elim` took about two
minutes, and explicit lexicographic lemmas brought it to about 7 s.

## Lessons

- The pilot's approach (a `Prop` specification, unfold the executable code,
  prove it matches) scaled from a model checker to a search procedure with
  mutable-style state, without changing the code under proof.
- Elaborated `Id.run do for … return` loops are tractable:
  `simp only [Id.run, bind, pure]` turns them into a `match` on
  `forIn`, and one lemma (`forIn_early`) covers every loop whose
  iterations either continue or stop early.
- Private definitions in the library are reachable by `change` to their
  body (`findExpandableBranch`). `open private` is not valid syntax at
  Lean 4.34.
- Lean features that look executable but are opaque to proof (derived
  `Ord` on recursive types) are a design hazard for any code we may want to
  verify later.

## Next steps

1. **The other systems' rules** (B&D Propositions 6.10–6.14: T, D, B, 4,
   4r sound for reflexive, serial, symmetric, transitive, Euclidean
   models). The framework is in place: each is one more `Sound` lemma,
   with the frame property as a hypothesis on the model in `SatBranch`.
2. **`systemKDt`**, which `gamen-validate`'s consistency check uses. It
   adds doxastic and temporal rules, so it first needs `Holds` extended
   beyond the basic language.
3. **Completeness** (Theorem 6.19). This is harder: it is about the
   fuel, blocking and saturation machinery that soundness could ignore,
   and about the countermodel the prover returns.
