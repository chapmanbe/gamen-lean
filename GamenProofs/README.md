# GamenProofs

Machine-checked proofs that gamen-lean's executable code implements the
Boxes and Diamonds (B&D) definitions it cites. Edition: `notes/bd-edition.md`.
Plan: `plans/formal-verification-pilot-2026-12-21.md`.

The method is "simple reference, proved-equivalent fast version":

1. `Spec.lean` states truth at a world (`Holds`) as a `Prop`, clause by
   clause from B&D Definition 1.7. No fuel, no `Except`, no `TreeSet`
   iteration: something you can check against the book by eye.
2. `Bridge.lean` proves that the executable `Gamen.satisfies` agrees with
   `Holds` (`satisfies_correct`). After that, a theorem about `Holds` is a
   theorem about the model checker.

Scope so far: the basic modal language (B&D Definition 1.2, plus `↔` from
Definition 1.3), on well-formed models (every successor of a world is a
world). Temporal, epistemic, STIT, deontic and ATL operators are not
covered; `Formula.isBasic` is `false` on them and the theorems assume it.

| Theorem | Says | B&D |
|---|---|---|
| `satisfies_correct` | `satisfies` never errors on basic formulas and returns `true` iff `Holds` | Def 1.7 |
| `satisfies_eq_true_iff` | the same, as one `↔` | Def 1.7 |
| `isTrueIn_correct` | `isTrueIn` computes truth in a model | Def 1.9 |
| `holds_iff_abbrev` | `↔` is the abbreviation `(A → B) ∧ (B → A)` | Def 1.3 |
| `mkFrame_wellFormed`, `mkModel_wellFormed` | models built by `mkFrame`/`mkModel` are well formed, so the bridge's hypothesis always holds for them | Def 1.6 |
| `holds_toNNF`, `holds_pushNeg` | `toNNF f` holds iff `f` does; `pushNeg f` iff `f` does not | Prop 1.8 (□/◇ cases) |
| `satisfies_toNNF` | `toNNF` does not change what `satisfies` returns | |

Every theorem is audited in `Tests/GamenProofs.lean`: the build fails if a
proof uses anything beyond `propext`, `Quot.sound` and `Classical.choice`
(so no `sorry` and no `native_decide`). Add each new theorem there.

Checked by planting a bug (2026-12-21): making `◇` use `allM` in
`Gamen/Semantics.lean` breaks `satisfies_correct`; dropping `mkFrame`'s
endpoint check breaks `mkFrame_wellFormed`; sending `pushNeg (□A)` to
`□ (pushNeg A)` breaks `nnf_basic_and_holds`.
