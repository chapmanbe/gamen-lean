# Soundness of gamen-validate's consistency check Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove that when `gamen-validate`'s consistency check (`classifyConsistency` in `Validate/Core.lean`) reports a formula set inconsistent through its tableau backend, no world of any model in the intended class satisfies the set: a reported conflict is a real conflict. The models are Kripke models with serial accessibility, a serial belief relation per agent, and a rank function per agent.

**Architecture:** The tableau backend is `consistencySystem`: `systemKDt` plus the doxastic D rule and the two ranking rules. It is gated by `checkTableauFragment`, which admits the basic modal language plus `belief` and `rankedBelief`, so the temporal rules never fire. The existing soundness chain (`GamenProofs/Tableau/`) is retargeted from Kripke `Model`/`Holds` to a combined spec model `CModel`/`HoldsC` that also interprets `belief` and `rankedBelief`. All existing theorem statements stay as they are. Then the doxastic and ranking rules are proved sound, and the result is lifted through the fragment gate to `classifyConsistency`.

**Tech Stack:** Lean 4.34.0, core Std, no Mathlib. Builds on `GamenProofs/` (`Spec`, `Bridge`, `Correspondence`, `Tableau/*`, merged 2026-12-21).

**Spec:**
- **The code under proof:** `Validate/Core.lean` (`consistencySystem`, `classifyConsistency`, backend name `"kdt+doxasticD"`); `Gamen/Fragment.lean` (`allowedInTableau`, `firstOffender`, `checkTableauFragment`); `Gamen/Temporal.lean` (`systemKDt`); `Gamen/Doxastic.lean` (`applyDoxasticDRule`: σ T B_a p ⟹ σ F B_a ¬p); `Gamen/RankingTheory.lean` (`applyRankedFunctionalityRule`, `applyRankedNegationSymmetryRule`, `tau`, `rankMaxBound = 2^63 − 1`, `rankMinBound = −2^63`).
- **B&D Ch. 6** (edition in `notes/bd-edition.md`): Defs 6.3–6.4, Thm 6.6, Prop 6.11 (D□, D◇ sound for serial models), §6.6's "sound for a class of models".
- **Belief:** KD belief, `B_a A` true at w iff A holds at every `a`-successor of w (`eSatisfies` in `Gamen/Epistemic.lean`); the D rule needs seriality. KD45 is not a B&D topic; cite no B&D number for it (as `Doxastic.lean` does).
- **Ranks:** Spohn 1988, "Ordinal Conditional Functions", Def 4 (p. 115) and two-sided rank τ(A) = κ(¬A) − κ(A) (p. 116), as cited in `RankingTheory.lean`. `rankedBelief a n φ` asserts τ_a(φ) = n, the same at every world. `tau` returns the sentinels `rankMaxBound` for valid φ and `rankMinBound` for unsatisfiable φ.

## Global Constraints

- No `sorry`, no `native_decide`, no `partial def` in `GamenProofs/`. Every theorem goes into `Tests/GamenProofs.lean`'s `#assert_kernel_only` (allowlist `propext`, `Quot.sound`, `Classical.choice`).
- **`Gamen/` and `Validate/` change only in Task 0**, the bug fix Brian approves. Any other library change: stop and ask.
- **Existing theorem statements are unchanged** (K, the six Table 6.4 systems, the pilot), checked by script against `main` as before.
- Private library definitions are reached by `change` to their body; `open private` does not parse at Lean 4.34.
- Cite B&D numbers checked against the PDF, Spohn as `RankingTheory.lean` does. American English.

## Design decisions (binding on the tasks)

1. **One combined spec model.** No Gamen model type interprets □, `belief` and `rankedBelief` together (`Model`, `EpistemicModel` and `KappaModel` are separate), so the spec defines one, in `GamenProofs/Spec.lean`:
   - `structure CModel where base : Model; dox : String → World → World → Prop; rank : String → Formula → Int`
   - `HoldsC m w`: the clauses of `Holds` on the basic constructors, using `m.base`; `belief a g`: `∀ v, m.dox a w v → HoldsC m v g`; `rankedBelief a n g`: `m.rank a g = n` (global, ignores `w`); `False` elsewhere.
   - `Formula.isCFrag`: structural; true on the basic constructors, and on `belief a g` and `rankedBelief a n g` when `g.isCFrag`.
   - `CModel.ofModel (m : Model) : CModel` with `dox := fun _ _ _ => False`, `rank := fun _ _ => 0`.
2. **The rank law is abstract.** The class assumes only `m.rank a (.not φ) = rankNeg (m.rank a φ)`, where `rankNeg n := if n = rankMaxBound then rankMinBound else if n = rankMinBound then rankMaxBound else -n`. It holds for every `KappaModel`'s `tau` (Task 5's bridge) and is all the ranking rules use. An abstract `rank` makes the class larger than the class of real κ-models, so the soundness theorem is stronger, not weaker.
3. **The class.** `consistencyClass : SemClass` with `C m := WellFormed m.base ∧ SerialP m.base.frame ∧ (∀ a, ∀ w ∈ m.base.frame.worlds, ∃ v, m.dox a w v) ∧ (∀ a φ, m.rank a (.not φ) = rankNeg (m.rank a φ))` and `Q m w := w ∈ m.base.frame.worlds`. Seriality of the base relation is for the D□/D◇ witness rules (Prop 6.11). The temporal rules never fire on `isCFrag` formulas, so they need no frame property.
4. **Only "inconsistent" is claimed.** `.definitely true` ("consistent") would need completeness, which is out of scope. The STIT backend (`"deontic-stit"`) is out of scope too.

## Task 0 needs Brian's approval: the bug the plan found

At the bounds, the negation-symmetry rule and `tau` disagree. `tau` gives τ(⊤) = `rankMaxBound` = 2^63 − 1 and τ(⊥) = `rankMinBound` = −2^63, but the rule demands τ(¬φ) = −τ(φ), and −(2^63 − 1) ≠ −2^63. Checked 2026-12-21 with `fs := [rankedBelief "a" rankMaxBound (p ∨ ¬p), rankedBelief "a" rankMinBound (¬(p ∨ ¬p))]`: `kappaSat` returns `true` for both at the one world of a one-world `KappaModel`, but `tableauConsistent consistencySystem 1000 fs` returns `.definitely false`. So `gamen-validate` calls a satisfiable set inconsistent. gamen-hs almost certainly shares this (Haskell's `negate maxBound` is `minBound + 1`). The proof of Task 3 cannot go through without the fix.

## Review Focus

1. **The rank sentinels.** τ = ±∞ is encoded as `rankMaxBound`/`rankMinBound`. Any rule or lemma that negates a rank must use `rankNeg`, not `-`. Pinned by Task 0's test and Task 3's proof.
2. **Opaque belief.** The tableau never decomposes `B_a A`. Its only rule is D, and closure compares `σ T B_a A` with `σ F B_a A` syntactically. Expected: sound for any meaning of `B_a`, plus seriality for D. Pinned by Task 3.
3. **Syntactic equality in the ranking rules.** The rules compare operands with `==` on `Formula` (derived `BEq`), so two syntactically different but equivalent operands never conflict. That is incomplete, but sound. Expected: the proofs use `formula_beq_iff`, and `rank` is a function of syntax.
4. **The gate is recursive.** `firstOffender` checks every subformula, so `□(G p)` is rejected, not just `G p`. Expected: Task 1's `firstOffender_none_iff` is proved by induction over `immediateSubformulas`.
5. **Vacuity.** The class must be inhabited, and real conflicts must be reported. Pinned by Task 5's one-world model in `consistencyClass` and the `#guard`s.

---

### Task 0: Fix the negation-symmetry rule at the rank bounds (library change; Brian approves first)

**Files:** Modify `Gamen/RankingTheory.lean`, `Tests/` (ranking tests), `tools/compare/intentional-divergences.md`.

- [ ] **Step 1:** Write the failing test: `tableauConsistent consistencySystem 1000 fs == .definitely true` for the `fs` above. Run `lake test`. Expected: FAIL (currently `.definitely false`).
- [ ] **Step 2:** Add `def rankNeg (n : Rank) : Rank` (as in Design decision 2) beside the bounds. In `applyRankedNegationSymmetryRule`, replace both `m != -n` with `m != rankNeg n`.
- [ ] **Step 3:** `lake test`, `lake exe slowtests` (RankingTheory is listed in CLAUDE.md), and `python3 tools/compare/compare.py`. Expected: all green except the known divergences. If the new test's input or anything like it is in the corpus, it is a new divergence. Either way, add an entry to `intentional-divergences.md` describing the bound case.
- [ ] **Step 4:** Commit: `Use rankNeg in the ranking negation-symmetry rule (bounds are asymmetric)`. Ask Brian before filing the issue on gamen-lean.

### Task 1: The combined spec and the fragment gate

**Files:** Modify `GamenProofs/Spec.lean`; create `GamenProofs/Fragment.lean`; modify `Tests/GamenProofs.lean`.

**Interfaces:** Produces `CModel`, `HoldsC`, `Formula.isCFrag`, `CModel.ofModel`, and `rankNeg` (import it from `Gamen.RankingTheory` after Task 0); `holdsC_ofModel_iff : f.isBasic = true → (HoldsC (CModel.ofModel m) w f ↔ Holds m w f)`; `isCFrag_of_isBasic`; `firstOffender_none_iff : f.firstOffender Formula.allowedInTableau = none ↔ f.isCFrag = true`; `checkTableauFragment_ok_iff : checkTableauFragment sys f = .ok () ↔ f.isCFrag = true`.

- [ ] **Step 1:** Audit the names; `lake build Tests.GamenProofs` fails.
- [ ] **Step 2:** Prove. `firstOffender` is well-founded recursion through `immediateSubformulas.attach.findSome?`. Rewrite with its equation lemma, use `List.findSome?_eq_none_iff`, and induct on `sizeOf` (`Formula.sizeOf_lt_of_mem_immediate`).
- [ ] **Step 3:** Commit: `Add a combined spec for belief and ranked belief, and prove the tableau fragment gate matches it`.

### Task 2: Retarget the soundness chain to `CModel`

**Files:** Modify `GamenProofs/Tableau/{Branch,Rules,Step,Soundness,Systems}.lean`, `Tests/GamenProofs.lean`.

**Interfaces:** `SemClass.C`/`Q`, `Interp`, `SatPF`, `SatWith`, `SatIn` take `CModel` and use `HoldsC` and `m.base.frame`. `AllBasic` in `Inv` becomes `AllCFrag` (`isCFrag`). `frameClass P` becomes `frameClassX P X` with `C m := WellFormed m.base ∧ P m.base.frame ∧ X m`, and `frameClass P := frameClassX P (fun _ => True)`. The Table 6.3 rule lemmas are restated for `frameClassX P X` with any `X`. `SatBranch` and `kClass` stay, now over `CModel`.

- [ ] **Step 1:** Retarget file by file, rebuilding each. Rule proofs that `simp only [Holds]` become `simp only [HoldsC]`; the clauses match.
- [ ] **Step 2:** Re-derive every K and Table 6.4 theorem whose statement mentions `Model`/`Holds` through `CModel.ofModel` and `holdsC_ofModel_iff`. A script checks their statements against `main`; Expected: identical.
- [ ] **Step 3:** `lake build GamenProofs Tests.GamenProofs`; Expected: success. Commit: `Retarget the tableau soundness chain to the combined spec model`.

### Task 3: The consistency system's rules are sound

**Files:** Create `GamenProofs/Tableau/Consistency.lean`; modify `Tests/GamenProofs.lean`.

**Interfaces:** Produces `consistencyClass`; `applyDoxasticDRule_sound`; `applyRankedFunctionalityRule_sound`; `applyRankedNegationSymmetryRule_sound`; `temporalRules_noRule` (all eight KDt temporal rules return `.noRule` on `isCFrag` formulas); `consistencySystem_rules : ∀ r ∈ consistencySystem.usedPrefixRules, SoundIn consistencyClass r`; `consistencySystem_witness` (D□, D◇ via Task 2's lemmas with `X` := the dox and rank conditions).

- [ ] **Step 1:** Audit the names; the build fails.
- [ ] **Step 2:** Prove. The ranking rules fire only when `b.formulas.any conflict`. Extract the witness `pf'` with `Array.any_eq_true'` and turn `==` into `=` with `formula_beq_iff`. Then `SatIn` of `b` is already false (functionality: `rank` is a function; negation symmetry: the rank law plus `rankNeg` arithmetic by `omega`), so the stack case is vacuous. The doxastic D rule uses `dox` seriality at `f σ`, which is a world by `Q`.
- [ ] **Step 3: Plant a bug.** In a scratch copy, state `applyRankedNegationSymmetryRule_sound` with the law `rank a (.not φ) = -(rank a φ)` instead of `rankNeg`, against the pre-Task-0 rule (from `git show`). Confirm the proof can't be finished at the bounds, and record what the stuck goal says.
- [ ] **Step 4:** Commit: `Prove the doxastic and ranking tableau rules sound`.

### Task 4: An "inconsistent" verdict is a real conflict

**Files:** Modify `GamenProofs/Tableau/Consistency.lean`, `Tests/GamenProofs.lean`, `GamenProofs/README.md`. `lakefile.toml`: if the `GamenProofs` lib cannot import `Validate.Core`, add the dependency there; that is not a library change.

**Interfaces:** Produces:
- `tableauConsistent_consistency_sound (hf : ∀ f ∈ fs, f.isCFrag = true) (h : tableauConsistent consistencySystem n fs = .definitely false) : ¬ ∃ (m : CModel) (w : World), consistencyClass.C m ∧ w ∈ m.base.frame.worlds ∧ ∀ f ∈ fs, HoldsC m w f`
- `classifyConsistency_sound (h : classifyConsistency fs = .verdict (.definitely false) "kdt+doxasticD") :` the same conclusion. There is no fragment hypothesis: it comes from the gate (`checkTableauFragment_ok_iff`) and from `firstUnsupported fs = none`.

- [ ] **Step 1:** Audit the names; the build fails.
- [ ] **Step 2:** Prove. Unfold `classifyConsistency`, `split` on `fs.any (·.hasAgentOperator)` (the true branch's backend string is `"deontic-stit"`, so it contradicts `h`), then on `firstUnsupported`.
- [ ] **Step 3:** README rows, with every hypothesis in the row.
- [ ] **Step 4:** Commit: `Prove an inconsistent verdict from the consistency check is a real conflict`.

### Task 5: The class is real: inhabited, and κ-models obey the rank law

**Files:** Create `GamenProofs/Kappa.lean`; modify `Tests/GamenProofs.lean`; create `docs/assessment/consistency-check-soundness-<date>.md`.

**Interfaces:** Produces `oneWorld_in_class : consistencyClass.C oneWorld`, where `oneWorld` has one world `"w"`, a reflexive base relation, `dox a w v := v = w`, and `rank := fun _ _ => 0`. Also `tau_not (hne : km.kWorlds ≠ ∅) (hprop : φ propositional, so truthSet succeeds) (hk : every κ value is in [0, 2^62)) : tau km a (.not φ) = (tau km a φ).map rankNeg`. If `tau_not` needs more hypotheses than these, record which ones, and why, in the assessment.

- [ ] **Step 1:** `#guard`s in `Tests/GamenProofs.lean` (verified 2026-12-21; each `classifyConsistency fs` is `.verdict v "kdt+doxasticD"` with `v` as given):
  - `[belief "a" p, belief "a" (¬p)]` → `.definitely false` (D for belief)
  - `[□p, □¬p]` → `.definitely false` (D for □)
  - `[rankedBelief "a" 2 p, rankedBelief "a" 3 p]` → `.definitely false` (functionality)
  - `[rankedBelief "a" 2 p, rankedBelief "a" 1 (¬p)]` → `.definitely false` (negation symmetry)
  - `[rankedBelief "a" 2 p, rankedBelief "a" (-2) (¬p)]` → `.definitely true`
  - `[belief "a" p, ¬p]` → `.definitely true` (belief is not knowledge)
  - Task 0's `fs` → `.definitely true` (after the fix)
- [ ] **Step 2:** Prove `oneWorld_in_class` and `tau_not`.
- [ ] **Step 3:** Assessment record: what's proved, and what it means for guideline validation (every conflict reported by the tableau backend is real; missed conflicts and the STIT backend are not covered); the Task 0 bug and how the proof found it; the abstract rank law and the `tau_not` hypotheses; next steps (the STIT backend, completeness, the JSON layer in `Validate/`).
- [ ] **Step 4:** `lake build`, `lake test`. Commit: `Record soundness of the consistency check`.

## Out of scope

Completeness ("consistent" verdicts); the deontic-STIT backend; `systemKDt`'s temporal rules (gated out; used only by `Gamen/Teaching.lean`); the JSON request and response layer; KD45 introspection.
