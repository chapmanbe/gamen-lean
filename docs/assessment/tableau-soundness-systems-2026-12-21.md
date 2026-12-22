# Tableau soundness for the Table 6.4 systems: assessment (2026-12-21)

Plan: `plans/tableau-soundness-systems-2026-12-21.md`. Follows
`tableau-soundness-k-2026-12-21.md`. B&D edition: the pinned Fall 2025 PDF
(SHA-256 checked against `notes/bd-edition.md`).

## What is proved

B&D Corollary 6.15 ("the tableau systems given in Table 6.4 are sound for
the respective classes of models"), for each of `systemKT`, `systemKD`,
`systemK4`, `systemKB` (which is KTB), `systemS4` and `systemS5`, and basic
formulas:

- `tableauProves_X_sound`: if the tableau for `ps ⊢ c` closes, then `c`
  holds at every world `w ∈ m.frame.worlds` of every well-formed model `m`
  whose frame has the Table 6.4 property, wherever all of `ps` hold.
- `tableauConsistent_X_sound`: a closed tableau for `fs` means no such
  world satisfies `fs`.
- `tableauProves_X_entails`: on such a model, `entails m ps c` returns
  `.ok true`.

On the way: each of the ten Table 6.3 rules is sound for its class
(Props 6.10–6.14), for any frame condition that implies the named property,
so S4's and S5's conjunctions reuse the same lemmas.

The frame properties are the pilot's `ReflexiveP` … `EuclideanP`, the same
predicates `Correspondence.lean` already ties to the executable
`FrameProperties` checks (`isReflexive_iff` …). So a caller can check the
hypothesis with code: `isReflexive m.frame = true` gives `ReflexiveP m.frame`.

44 new theorems in `GamenProofs/Tableau/Systems.lean` (532 lines), 162 in
`Order.lean` and `Tableau/` together. All are in the `#assert_kernel_only`
audit. `#guard`s in `Tests/GamenProofs.lean` check that each system proves
its characteristic axiom at fuel 100 (T, D, 4, B, 5, and 4 for S4) and that
K and K4 do not prove T, so the theorems are not vacuous.

Planted bugs, each breaking the build:

- `tBoxRule_sound` restated for serial instead of reflexive frames;
- `fourRBoxRule` added to `systemK4`'s rules (4r is unsound for merely
  transitive frames);
- a `#guard` expecting KD to fail on `□p → ◇p`.

## The design: a class of models

B&D §6.6 calls a rule sound for a class of models if it keeps a branch
satisfiable in a model from the class. The K proof had no class. Adding one
needed more than a condition on models, because the pilot's frame
properties hold only on `fr.worlds`, while an interpretation may send a
prefix to any `World` string. So a `SemClass` has two parts: a model
condition `C`, and a condition `Q` on the worlds an interpretation may use.
`Q` must be closed under successors in models of the class. That is
exactly what lets □F and ◇T extend the interpretation to a fresh child.
For the frame classes, `C` is well-formedness plus the property and `Q` is
membership in `worlds`; well-formedness gives closure.

For K, both conditions are `True` (`kClass`), and satisfiability in
`kClass` is the old `SatBranch`. The five K theorems became one-line
corollaries, with statements unchanged (checked by script against `main`).
The rework of the K files was mechanical: 294 lines added and 130 removed,
mostly extra `C` and `Q` arguments. The one new pass proof was the witness
pass, which KD's D rules go through. `forIn_early` covered its `Array` loop
after `Array.forIn_toList`.

## B&D's proofs and prefix-closure, again

The K record found that B&D's proof of Theorem 6.6 uses prefix-closure
without stating it (the new prefix has no children yet). The B and 4r
proofs here rely on it a second way. B□ applies to σ.n T □A and adds
σ T A. B&D justify `R f(σ) f(σ.n)` with "since f is an interpretation of
prefixes on the branch". That needs σ itself on the branch, which B&D
don't check. In the code, the parent comes from the path (`parentOf?`), so
nothing in the rule puts σ on the branch; `PrefixClosed` does. The same
invariant from the K proof covered both uses, and no new one was needed.

## Notes

- **S5 runs B□ and B◇**, which Table 6.4 does not list for S5. They are
  sound for S5's class because reflexive and euclidean give symmetric on
  worlds (`symmetric_of_refl_eucl`). The S5 theorem assumes exactly Table
  6.4's three properties.
- **The hypotheses are stronger than B&D's**: well-formed models, and the
  root world in `worlds`. These are the conditions under which the pilot's
  frame predicates mean what Table 2.1 says, and every model built by
  `mkFrame`/`mkModel` is well formed (`mkModel_wellFormed`).
- Private library definitions (`parentOf?`, `findExpandableBranch`) can't
  be named in another module's theorems at Lean 4.34. The proofs reach
  them by `change`, and `parentOf_spec` is stated over the body of
  `parentOf?`.

## Next steps

1. **`systemKDt`**, which `gamen-validate`'s consistency check uses. Its
   temporal and doxastic rules need `Holds` extended beyond the basic
   language first. This is the step that reaches the guideline-validation
   pipeline.
2. **Completeness** (Theorem 6.19) and the countermodels: the fuel,
   blocking and saturation machinery that soundness could ignore.
