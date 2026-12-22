# Soundness of the KT, KD, K4, KTB, S4 and S5 tableau provers Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove that when `tableauProves sys` answers `.definitely true` for `sys` ∈ {`systemKT`, `systemKD`, `systemK4`, `systemKB`, `systemS4`, `systemS5`}, the conclusion holds at every world of every well-formed model in that system's frame class (B&D Props 6.10–6.14, Table 6.4), and that the executable `entails` then returns `true` on those models.

**Architecture:** The K proof (`GamenProofs/Tableau/`, merged 2026-12-21) is generalized over a *semantic class* `S`: a condition `S.C` on models plus a condition `S.Q` on the worlds an interpretation may use, closed under successors. Satisfiability becomes `SatIn S`; with `kClass` (both conditions `True`) it is exactly the old `SatBranch`, so the K theorems keep their statements. Each Table 6.3 rule is then proved sound for the class its proposition names, the passes are generalized from `systemK` to any system whose rules are sound for `S`, and one driver theorem yields a soundness corollary per system.

**Tech Stack:** Lean 4.34.0, core Std, no Mathlib. Builds on `GamenProofs/Spec`, `Bridge`, `Correspondence` (frame properties `ReflexiveP` … `EuclideanP`) and `Tableau/{Branch,Rules,Step,Soundness}`.

**Spec:** B&D, edition in `notes/bd-edition.md` (SHA-256 `3c50d5da…bc453`, checked 2026-12-21), §6.6, via `pdftotext notes/bd-screen.pdf -`:
- "We say a rule is sound for a class of models if, whenever a branch in a tableau is satisfiable in a model from that class, the branch resulting from applying the rule is also satisfiable in a model from that class."
- **Table 6.3.** T□: σ T □A ⟹ σ T A. T◇: σ F ◇A ⟹ σ F A. D□: σ T □A ⟹ σ T ◇A. D◇: σ F ◇A ⟹ σ F □A. B□: σ.n T □A ⟹ σ T A. B◇: σ.n F ◇A ⟹ σ F A. 4□: σ T □A ⟹ σ.n T □A (σ.n used). 4◇: σ F ◇A ⟹ σ.n F ◇A (σ.n used). 4r□: σ.n T □A ⟹ σ T □A. 4r◇: σ.n F ◇A ⟹ σ F ◇A.
- **Prop 6.10** T□, T◇ sound for reflexive models. **6.11** D□, D◇ for serial. **6.12** B□, B◇ for symmetric. **6.13** 4□, 4◇ for transitive. **6.14** 4r□, 4r◇ for euclidean.
- **Table 6.4.** T = KT: reflexive. D = KD: serial. K4: transitive. B = KTB: reflexive, symmetric. S4 = KT4: reflexive, transitive. S5 = KT4B: reflexive, transitive, euclidean.
- Code: `Gamen/Tableau.lean` (rules after `/-! ### Additional modal rules (B&D Table 6.3) -/`; systems after `/-! ### Systems (B&D Table 6.4) -/`).
Context: `plans/tableau-soundness-k-2026-12-21.md`, `docs/assessment/tableau-soundness-k-2026-12-21.md`.

## Global Constraints

- No `sorry`, no `native_decide`, no `partial def` in `GamenProofs/`.
- Every theorem goes into `Tests/GamenProofs.lean`'s `#assert_kernel_only` (allowlist `propext`, `Quot.sound`, `Classical.choice`).
- **`Gamen/` is not changed.** If a proof needs a library change, stop and ask Brian.
- **The K theorems keep their exact statements** (`tableauProves_K_sound`, `tableauConsistent_K_sound`, `tableauProves_K_entails`, `buildTableau_K_sound`, `applyAllRules_K_sound`); they become corollaries of the general ones.
- Frame properties are the pilot's `ReflexiveP`, `SerialP`, `SymmetricP`, `TransitiveP`, `EuclideanP` (`GamenProofs/Correspondence.lean`), which quantify over `fr.worlds` only. Do not define new ones.
- Scope: basic formulas (`Formula.isBasic`). `systemKDt`, completeness and the `.definitely false` verdicts are out of scope.
- Private library definitions (`parentOf?`, `findExpandableBranch`, `isAtomic`) are reached with `change` to their body; `open private` does not parse at Lean 4.34.
- Cite B&D numbers exactly as under **Spec**. American English.

## Design decisions (made here, binding on the tasks)

1. **Why a world condition `Q`.** The frame properties hold only on `fr.worlds`, but an interpretation can send a prefix anywhere. So the class carries `Q m w` ("w may be used"), and `SatIn` requires `Q m (f σ)` for every prefix on the branch. For the frame classes, `Q m w := w ∈ m.frame.worlds` and `C` includes `WellFormed m`, which makes `Q` closed under successors; that closure is what lets □F/◇T extend `f` to a fresh child. For `kClass`, `Q` is `True`, which recovers the unrestricted K statement.
2. **S5 runs B□/B◇** (not in Table 6.4). Their soundness for S5's class needs symmetry, derived on worlds from reflexive + euclidean (`symmetric_of_refl_eucl`). S5's class is exactly Table 6.4's (reflexive, transitive, euclidean). Symmetry is not added as an assumption.
3. **`systemKB` is KTB** (reflexive + symmetric), as its docstring says. The theorem is named `tableauProves_KB_sound` after the Lean name, and its docstring says KTB.
4. **KD's D rules are witness rules** (`tryWitnessPass`, a `for pf in b.formulas` loop over an `Array`). Reuse `forIn_early` through `Array.forIn_toList` (or the equivalent lemma at 4.34); do not write a second early-return lemma.

## Review Focus

1. **A rule placed in the wrong system.** If `fourRBoxRule` were in `systemK4`, K4's theorem must fail to prove: 4r is unsound for merely transitive models. Pinned by Task 4's planted bug.
2. **Prefixes outside the model's worlds.** Root `w ∉ m.frame.worlds`, or a fresh child sent to a successor outside `worlds` in an ill-formed model, would let the frame property fail where it is used. Expected: final theorems assume `WellFormed m` and `w ∈ m.frame.worlds`, and `SatIn` carries `Q` for every branch prefix. Pinned by Task 1's `kClass_satIn_iff` (K unchanged) and Task 2's use of `Q` in every frame-property step.
3. **B□/B◇/4r on the root.** `parentOf?` returns `none` for a length-1 prefix, so these rules must not fire at `1`; when they fire at σ.n, the parent σ must be on the branch (from `PrefixClosed`). Pinned by Task 2's `parentOf_spec`.
4. **Non-vacuity.** Each system's characteristic axiom must actually be proved (`.definitely true` at fuel 100), so the theorems are not vacuous: T `□p → p` (KT), D `□p → ◇p` (KD), 4 `□p → □□p` (K4, S4), B `p → □◇p` (KTB), 5 `◇p → □◇p` (S5); and `systemK` must answer `.definitely false` on `□p → p`. Pinned by Task 4's `#guard`s.
5. **The D rules add a ◇/□ formula, not a witness.** D□ adds `σ T ◇A` at the *same* prefix; ◇T then creates the witness. Soundness of D□ needs seriality at `f σ` (so `Q`), not a fresh prefix. Pinned by Task 2's `dBoxRule_sound`.

---

### Task 1: Generalize the K proof over a semantic class

**Files:** Modify `GamenProofs/Tableau/{Branch,Rules,Step,Soundness}.lean`, `Tests/GamenProofs.lean`.

**Interfaces:**
- Produces, in `Branch.lean`:
  - `structure SemClass where C : Model → Prop; Q : Model → World → Prop; closed : ∀ m, C m → ∀ w v, Q m w → v ∈ m.frame.accessible w → Q m v`
  - `def SatIn (S : SemClass) (b : Branch) : Prop := ∃ m f, S.C m ∧ (∀ σ, OnBranch b σ → S.Q m (f σ)) ∧ SatWith m f b`
  - `def kClass : SemClass` (both conditions `fun … => True`); `theorem kClass_satIn_iff : SatIn kClass b ↔ SatBranch b`
  - `closed_unsat` restated or complemented as `closed_unsatIn : Inv b → b.isClosed = true → ¬ SatIn S b`
- Produces, in `Rules.lean`: `def SoundIn (S : SemClass) (r : Rule) : Prop` (as `Sound`, with `SatIn S` for `SatBranch`); `stack_same`/`split_same`'s `hsat` gains `S.C m → (∀ σ, OnBranch b σ → S.Q m (f σ)) →` before `Interp …`; `stack_fresh` carries `Q` to the fresh child via `S.closed`; every K rule lemma becomes `∀ S, SoundIn S r` (they never use `C` or `Q`). Keep `Sound r` as `SoundIn kClass r` or drop it, whichever leaves fewer call sites.
- Produces, in `Step.lean`: `def GoodIn (S : SemClass) (b : Branch) (bs : List Branch) : Prop`; `tryPriority1_sound (h : ∀ r ∈ sys.usedPrefixRules, SoundIn S r) : SoundIn S (tryPriority1 sys)`; `tryPriority1Pass_sound`, `tryBetaPass_sound` for any `sys` with that hypothesis; `tryWitnessPass_sound (h : ∀ r ∈ sys.witnessRules, SoundIn S r)`; `applyAllRules_sound (hp : ∀ r ∈ sys.usedPrefixRules, SoundIn S r) (hw : ∀ r ∈ sys.witnessRules, SoundIn S r) (h : Inv b) : GoodIn S b (applyAllRules sys b)`.
- Produces, in `Soundness.lean`: `go_soundIn`, `buildTableau_soundIn`, and `tableauProves_soundIn (hp hw : …) (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true) (h : tableauProves sys n ps c = .definitely true) : ∀ m w, S.C m → S.Q m w → (∀ p ∈ ps, Holds m w p) → Holds m w c`; and `tableauConsistent_soundIn` likewise. Extract `entails_of_holds (hwf : WellFormed m) (hps) (hc) (h : ∀ w ∈ m.frame.worlds, (∀ p ∈ ps, Holds m w p) → Holds m w c) : entails m ps c = .ok true` from the body of `tableauProves_K_entails`.

- [ ] **Step 1:** Add the new names to the audit; `lake build Tests.GamenProofs`. Expected: FAIL, unknown identifiers.
- [ ] **Step 2:** Generalize, file by file in dependency order, rebuilding each (`lake build GamenProofs.Tableau.<File>`). `tryWitnessPass_sound` is new work here: the loop is over an `Array`; see Design decision 4. The fresh-child case uses `S.closed m hC (f σ) v hQσ hv`.
- [ ] **Step 3:** Restate the five K theorems as one-line corollaries with `kClass` and `kClass_satIn_iff`, statements unchanged character for character (`git diff` shows only their proofs changed).
- [ ] **Step 4:** `lake build GamenProofs Tests.GamenProofs`. Expected: success. Commit: `Generalize the tableau soundness proof over a semantic class`.

### Task 2: The Table 6.3 rules are sound for their classes (Props 6.10–6.14)

**Files:** Create `GamenProofs/Tableau/Systems.lean`; modify `Tests/GamenProofs.lean`.

**Interfaces:**
- Consumes: `SemClass`, `SoundIn`, `stack_same`, `onBranch_of_child`, `PrefixClosed` (inside `Inv`), Task 1.
- Produces:
  - `def frameClass (P : Frame → Prop) : SemClass` with `C m := WellFormed m ∧ P m.frame`, `Q m w := w ∈ m.frame.worlds`, `closed` from `WellFormed`.
  - `parentOf_spec : parentOf? σn = some σ → σn.isChildOf σ = true ∧ 2 ≤ σn.path.length` (unfold the private `parentOf?` by `change`), and `parent_onBranch : Inv b → OnBranch b σn → parentOf? σn = some σ → OnBranch b σ` (from `PrefixClosed`).
  - `symmetric_of_refl_eucl : ReflexiveP fr → EuclideanP fr → SymmetricP fr`.
  - For any `P` that implies the named property (`(hP : ∀ fr, P fr → ReflexiveP fr)` etc., so S4's and S5's conjunctions reuse them): `tBoxRule_sound`, `tDiamondRule_sound` (Reflexive, 6.10); `dBoxRule_sound`, `dDiamondRule_sound` (Serial, 6.11); `bBoxRule_sound`, `bDiamondRule_sound` (Symmetric, 6.12); `fourBoxRule_sound`, `fourDiamondRule_sound` (Transitive, 6.13); `fourRBoxRule_sound`, `fourRDiamondRule_sound` (Euclidean, 6.14). Each concludes `SoundIn (frameClass P) <rule>`.

- [ ] **Step 1:** Audit names; build fails.
- [ ] **Step 2:** Prove. All ten are `stack_same` instances: the additions sit at prefixes already on the branch (σ itself; a used child for 4; the parent for B and 4r, via `parent_onBranch`). The frame property is applied at `f σ`, which is in `worlds` by `Q`. Additions stay basic (◇A, □A of a basic A). Follow B&D's proof text for the □ cases and do the ◇ "Exercise" cases dually.
- [ ] **Step 3: Plant a bug.** In a scratch copy of the T□ proof, state `tBoxRule_sound` for `frameClass SerialP` instead; confirm it does not go through. (No library change.)
- [ ] **Step 4:** Build passes. Commit: `Prove the Table 6.3 rules sound for their frame classes (B&D Props 6.10-6.14)`.

### Task 3: Each system is sound (Table 6.4)

**Files:** Modify `GamenProofs/Tableau/Systems.lean`, `Tests/GamenProofs.lean`.

**Interfaces:**
- Consumes: Task 1's `tableauProves_soundIn`, `tableauConsistent_soundIn`, `entails_of_holds`; Task 2's rule lemmas.
- Produces, for X ∈ {KT, KD, K4, KB, S4, S5} with P_X from Table 6.4 (KT: `ReflexiveP`; KD: `SerialP`; K4: `TransitiveP`; KB: `ReflexiveP ∧ SymmetricP`; S4: `ReflexiveP ∧ TransitiveP`; S5: `ReflexiveP ∧ TransitiveP ∧ EuclideanP`):
  - `tableauProves_X_sound (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true) (h : tableauProves systemX n ps c = .definitely true) : ∀ m, WellFormed m → P_X m.frame → ∀ w ∈ m.frame.worlds, (∀ p ∈ ps, Holds m w p) → Holds m w c`
  - `tableauConsistent_X_sound`: from `= .definitely false`, `¬ ∃ m w, WellFormed m ∧ P_X m.frame ∧ w ∈ m.frame.worlds ∧ ∀ p ∈ fs, Holds m w p`
  - `tableauProves_X_entails`: same hypotheses as `_sound`, plus `(hwf : WellFormed m) (hP : P_X m.frame)`, concluding `entails m ps c = .ok true`
  - one rule-list lemma per system, e.g. `systemS5_rules : ∀ r ∈ systemS5.usedPrefixRules, SoundIn (frameClass P_S5) r` (S5's B rules use `symmetric_of_refl_eucl`), and `systemKD_witness : ∀ r ∈ systemKD.witnessRules, SoundIn (frameClass SerialP) r`.

- [ ] **Step 1:** Audit names; build fails.
- [ ] **Step 2:** Prove: each system is the rule-list lemma plus three one-line corollaries.
- [ ] **Step 3: Plant a bug.** In `Gamen/Tableau.lean`, add `fourRBoxRule` to `systemK4`'s rule list; `lake build GamenProofs`; Expected: `systemK4_rules` fails (Review Focus 1). Revert with `git checkout Gamen/Tableau.lean` and confirm `git diff --stat Gamen/` is empty.
- [ ] **Step 4:** Build passes. Commit: `Prove the KT, KD, K4, KTB, S4 and S5 tableau provers sound (B&D Table 6.4)`.

### Task 4: Non-vacuity checks and the record

**Files:** Modify `Tests/GamenProofs.lean`, `GamenProofs/README.md`; create `docs/assessment/tableau-soundness-systems-2026-12-21.md`.

- [ ] **Step 1:** In `Tests/GamenProofs.lean`, with `p := Formula.atomF ⟨"p"⟩`, add `#guard`s (verified 2026-12-21; all evaluate as stated):
  - `tableauProves systemKT 100 [] (.implies (.box p) p) == .definitely true`
  - `tableauProves systemKD 100 [] (.implies (.box p) (.diamond p)) == .definitely true`
  - `tableauProves systemK4 100 [] (.implies (.box p) (.box (.box p))) == .definitely true`
  - `tableauProves systemKB 100 [] (.implies p (.box (.diamond p))) == .definitely true`
  - `tableauProves systemS4 100 [] (.implies (.box p) (.box (.box p))) == .definitely true`
  - `tableauProves systemS5 100 [] (.implies (.diamond p) (.box (.diamond p))) == .definitely true`
  - `tableauProves systemK 100 [] (.implies (.box p) p) == .definitely false` and the same for `systemK4`
  If `Verdict` lacks `BEq`, use `match … with | .definitely true => true | _ => false`.
- [ ] **Step 2:** README: add a row per system theorem family with its B&D number, and state the hypotheses (`isBasic`, `WellFormed`, `w ∈ worlds`, the frame property) in the rows, not only in prose.
- [ ] **Step 3:** Assessment record: what's proved; the `Q` design and why the K statement survived it; whether any B&D proof in §6.6 needed an unstated assumption (as Thm 6.6 needed prefix-closure; check B□, B◇, 4r for their use of the parent being on the branch); S5's extra B rules; what remains (`systemKDt`, completeness).
- [ ] **Step 4:** `lake build`, `lake test` pass. Commit: `Record tableau soundness for the Table 6.4 systems`.

## Out of scope

Completeness (Theorem 6.19); `systemKDt` and the temporal/doxastic rules; any change to `Gamen/`; the `.definitely false` and `.unknown` verdicts.
