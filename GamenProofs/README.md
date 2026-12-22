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

The tableau proofs (`Tableau/`, plan `plans/tableau-soundness-k-2026-12-21.md`)
cover soundness of the K prover and of KT, KD, K4, KTB, S4 and S5
(plan `plans/tableau-soundness-systems-2026-12-21.md`), not completeness,
and not `systemKDt`.
`Order.lean` proves the orders behind the prover's `TreeSet`s lawful, which
needed `Formula`'s derived `Ord` replaced by the structural `Formula.cmp`
(same order, checked in `Tests/FormulaOrder.lean`).

| Theorem | Says | B&D |
|---|---|---|
| `satisfies_correct` | `satisfies` never errors on basic formulas and returns `true` iff `Holds` | Def 1.7 |
| `satisfies_eq_true_iff` | the same, as one `↔` | Def 1.7 |
| `isTrueIn_correct` | `isTrueIn` computes truth in a model | Def 1.9 |
| `holds_iff_abbrev` | `↔` is the abbreviation `(A → B) ∧ (B → A)` | Def 1.3 |
| `mkFrame_wellFormed`, `mkModel_wellFormed` | models built by `mkFrame`/`mkModel` are well formed, so the bridge's hypothesis always holds for them | Def 1.6 |
| `holds_toNNF`, `holds_pushNeg` | `toNNF f` holds iff `f` does; `pushNeg f` iff `f` does not | Prop 1.8 (□/◇ cases) |
| `satisfies_toNNF` | `toNNF` does not change what `satisfies` returns | |
| `k_valid`, `necessitation` | K is valid; □ preserves truth in a model | Prop 1.19, 1.13 |
| `isSerial_iff` … `isEuclidean_iff` | the `FrameProperties` checks compute the Table 2.1 properties | Table 2.1 |
| `table21_D` … `table21_five` | property ⇒ every instance of D, T, B, 4, 5 is true | Thm 2.1 |
| `thm26_D` … `thm26_five` | formula valid in the frame ⇒ property | Def 2.4, Thm 2.6 |
| `defines_D` … `defines_five` | each formula defines its class of frames | Def 2.5 |
| `satisfies_T` | in a reflexive model, `satisfies` returns `true` on □A → A | Thm 2.1 |
| `closed_unsat` | a closed branch (σ T A and σ F A, or σ T ⊥) is unsatisfiable | Prop 6.5 |
| `propositionalRule_sound` … `diamondTrueRule_sound` | each K rule keeps a satisfiable branch satisfiable | Tables 6.1–6.2 |
| `applyAllRules_K_sound` | one expansion step of the K prover keeps some branch satisfiable | Thm 6.6 (step) |
| `buildTableau_K_sound` | a tableau whose starting branch is satisfiable never closes | Thm 6.6 |
| `tableauProves_K_sound` | `tableauProves systemK` closing for `ps ⊢ c` means `c` holds wherever `ps` do | Cor 6.7 |
| `tableauConsistent_K_sound` | `tableauConsistent systemK` answering "inconsistent" means no world satisfies the set | Cor 6.7 |
| `tableauProves_K_entails` | when the K tableau proves `ps ⊢ c`, `entails m ps c` returns `true` on every well-formed model | Cor 6.7, Def 1.23 |
| `SatIn`, `SoundIn`, `tableauProves_soundIn` | the K proof, for any class of models (a model condition, and the worlds an interpretation may use) and any system whose rules are sound for it; `kClass` gives back the K theorems | §6.6 |
| `tBoxRule_sound` … `fourRDiamondRule_sound` | each Table 6.3 rule is sound for well-formed models with its frame property: T reflexive, D serial, B symmetric, 4 transitive, 4r euclidean | Props 6.10–6.14 |
| `tableauProves_KT_sound`, `_KD_`, `_K4_`, `_KB_`, `_S4_`, `_S5_` | for basic `ps`, `c`: if the system's tableau closes for `ps ⊢ c`, then `c` holds at every world `w ∈ m.frame.worlds` of every well-formed model `m` with the Table 6.4 frame property (KB is KTB: reflexive, symmetric; S5: reflexive, transitive, euclidean) where all `ps` hold | Cor 6.15, Table 6.4 |
| `tableauConsistent_X_sound` | for basic `fs`: a closed tableau means no world of a well-formed model of the class satisfies `fs` | Cor 6.15, Table 6.4 |
| `tableauProves_X_entails` | for basic `ps`, `c`, on a well-formed model with the frame property: `entails m ps c` returns `true` | Cor 6.15, Def 1.23 |

Every theorem is audited in `Tests/GamenProofs.lean`: the build fails if a
proof uses anything beyond `propext`, `Quot.sound` and `Classical.choice`
(so no `sorry` and no `native_decide`). Add each new theorem there.

Checked by planting a bug (2026-12-21): making `◇` use `allM` in
`Gamen/Semantics.lean` breaks `satisfies_correct`; dropping `mkFrame`'s
endpoint check breaks `mkFrame_wellFormed`; sending `pushNeg (□A)` to
`□ (pushNeg A)` breaks `nnf_basic_and_holds`; making `isReflexive`
always `true` breaks `isReflexive_iff`.

Record of the pilot: `docs/assessment/formal-verification-pilot-2026-12-21.md`.
