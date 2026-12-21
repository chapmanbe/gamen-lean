# Soundness of the K tableau prover Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove that when `tableauProves systemK` answers `.definitely true`, the conclusion really follows from the premises in every Kripke model (B&D Theorem 6.6 and Corollary 6.7), against the spec `GamenProofs.Holds` from the pilot.

**Architecture:** Follow B&D's proof of Theorem 6.6: a *satisfiable branch* has a model and an interpretation of its prefixes (Defs 6.3–6.4). Each K rule keeps some branch satisfiable, a closed branch is not satisfiable (Prop 6.5), and so a tableau that closes started from an unsatisfiable set. Lift that through the passes (`applyAllRules`) and the fuel-driven driver (`buildTableau.go`) by the invariant "some branch in the list is satisfiable." Soundness never needs termination, so fuel, blocking, saturation bookkeeping and the `scanStart`/`expanded` fields play no role in the proof.

**Tech Stack:** Lean 4.34.0, core Std. No Mathlib. Builds on `GamenProofs/` (pilot, merged 2026-12-21: `Spec`, `Bridge`, `Correspondence`).

**Spec:** B&D, edition in `notes/bd-edition.md` (SHA-256 checked 2026-12-21), Chapter 6, read via `pdftotext`:
- **Def 6.3.** An interpretation of a prefix set P in M is `f : P → W` with `R f(σ) f(σ.n)` whenever σ and σ.n are both in P. M satisfies `σ T A` iff `M, f(σ) ⊩ A`; `σ F A` iff `M, f(σ) ⊮ A`.
- **Def 6.4.** Γ is satisfiable iff some M and interpretation f of P(Γ) satisfy every member.
- **Prop 6.5.** Γ containing `σ T A` and `σ F A` is unsatisfiable.
- **Theorem 6.6 (Soundness).** If Γ has a closed tableau, Γ is unsatisfiable. Proof: extending a satisfiable tableau by any rule gives a satisfiable tableau.
- **Cor 6.7.** If Γ ⊢ A then Γ ⊨ A (via Δ = {1 F A, 1 T B₁, …}, `f(1) = w`).
- Rules: Tables 6.1 (propositional), 6.2 (□T, □F, ◇T, ◇F). Code: `Gamen/Tableau.lean`.
Context: `plans/formal-verification-pilot-2026-12-21.md`, `docs/assessment/formal-verification-pilot-2026-12-21.md`.

## Global Constraints

- No `sorry`, no `native_decide`, no `partial def` in `GamenProofs/`.
- Every theorem goes into `Tests/GamenProofs.lean`'s `#assert_kernel_only` (allowlist `propext`, `Quot.sound`, `Classical.choice`).
- **`Gamen/` is not changed.** If a proof needs a library change (a bug, or a loop too opaque to reason about), stop and ask Brian. A behavior-preserving rewrite needs `lake test`, `lake exe slowtests`, and `python3 tools/compare/compare.py` all green, in its own commit.
- Scope: `systemK` and basic formulas (`Formula.isBasic`). KT, KD, KB, K4, S4, S5 (Props 6.10–6.14) are follow-ups.
- Cite B&D numbers exactly as under **Spec**. American English.
- **Timebox Task 1** to one session. If the order instances are not done by then, stop and report: the rest of the plan depends on them.

## Review Focus

1. **The fresh prefix is really fresh.** `freshPrefix` falls back to `σ.extend (size + 1)` if all `size + 1` candidates are used. Expected: that can't happen (pigeonhole). Task 2 proves `freshPrefix_not_mem`.
2. **The fresh prefix has no descendants already on the branch.** If `σ.n` is new but `σ.n.k` were present, extending `f` at `σ.n` would add a Def 6.3 constraint B&D's proof ignores. Expected: branches are prefix-closed. Task 2 proves the invariant is kept.
3. **`σ T ⊥` closes a branch** (a gamen-hs extra, not in B&D §6.2). It must be sound too: `Holds _ _ .bot` is `False` (Task 2's `closed_unsat`).
4. **Temporal rules sit in the K priority list.** `futureBox…` rules are unsound for `Holds`, which makes them `False`. Expected: they never fire, because every formula on the branch stays basic. Task 3 proves they return `.noRule` on basic formulas, and Task 2 keeps `AllBasic`.
5. **The theorem covers only `.definitely true`.** `.stillOpen` and `.exhausted` claim nothing; the final theorem's hypothesis is exactly `= .definitely true`, including fuel `0`.

---

### Task 1: Lawful orders for the tableau's keys

The derived `Ord` instances on `Sign`, `Prefix`, `Formula` and `PrefixedFormula` have no `Std.TransCmp`/`Std.LawfulEqCmp` instances (Lean 4.34 has no derive handler for them; checked 2026-12-21). Without them, no `TreeSet` lemma (`mem_insert`, `contains_iff_mem`, `mem_toList`) applies to `Branch.members` or `Branch.prefixes`.

**Files:** Create `GamenProofs/Order.lean`. Move `atom_compare_eq` and the two `scoped` `Atom` instances there from `Correspondence.lean` (which then imports `Order`). Modify `Tests/GamenProofs.lean`.

**Interfaces (Produces):** `scoped instance`s of `Std.TransCmp` and `Std.LawfulEqCmp` for `compare` on `Atom`, `Sign`, `Prefix`, `Formula`, `PrefixedFormula` (in `namespace GamenProofs`). Theorems behind them, audited by name: `formula_compare_eq_iff : compare f g = .eq ↔ f = g`, `formula_compare_swap : compare f g = (compare g f).swap`, `formula_compare_isLE_trans`, and the same three for `Prefix`, `Sign`, `PrefixedFormula`.

- [ ] **Step 1:** Add the theorem names to `#assert_kernel_only`, plus `#guard`s that still pass afterward, e.g. `compare (Formula.atom "p") (.atom "q") == .lt`. Build fails.
- [ ] **Step 2:** Prove. Approach: derived `compare` is "constructor index first, then fields left to right with `Ordering.then`." Prove a lemma for `Ordering.then` (swap and transitivity of a lexicographic pair). Then do `Formula` by induction, handling the 30 constructors via `cases` on both or all three arguments, with `simp` on the unfolded derived function (see `atom_compare_eq` for how to see through it). `List String` (`groupStit`'s coalition fields) and `List Nat` (`Prefix.path`) use core's `List` `Ord`: check `#synth` for lawful instances first, and prove them if absent.
- [ ] **Step 3:** `lake build GamenProofs Tests.GamenProofs` passes. Commit: `Prove the derived orders on Formula and tableau keys are lawful`.

### Task 2: Branch semantics and invariants

**Files:** Create `GamenProofs/Tableau/Branch.lean`; modify tests.

**Interfaces (Produces), in `namespace GamenProofs`:**
- `Interp (m : Model) (P : Std.TreeSet Prefix) (f : Prefix → World) : Prop := ∀ σ τ, σ ∈ P → τ ∈ P → τ.isChildOf σ = true → f τ ∈ m.frame.accessible (f σ)` (Def 6.3)
- `SatPF (m) (f) (pf : PrefixedFormula) : Prop`: `Holds m (f pf.pfx) pf.formula` for `.T`, its negation for `.F` (Def 6.3)
- `SatBranch (b : Branch) : Prop := ∃ m f, Interp m b.prefixes f ∧ ∀ pf ∈ b.formulas.toList, SatPF m f pf` (Def 6.4)
- `Inv (b : Branch) : Prop`, the conjunction of: `Coherent` (`pf ∈ b.members ↔ pf ∈ b.formulas.toList`; `σ ∈ b.prefixes ↔ ∃ pf ∈ b.formulas.toList, pf.pfx = σ`), `PrefixClosed` (every `τ ∈ prefixes` other than `root` has `⟨τ.path.dropLast⟩ ∈ prefixes`, and every path is nonempty), and `AllBasic` (every formula on the branch has `isBasic`).
- `inv_ofList`: `Inv (Branch.ofList (proofAssumptions ps c))` when all are basic; `sat_ofList_root`: from `m, w` making the premises true and the conclusion false, `SatBranch` of that branch, with `f := fun _ => w` (Cor 6.7's `f(1) = w`). Same for `ofList (fs.map (pfTrue .root))`.
- `inv_addUnique`: adding prefixed formulas that are basic and whose prefix is on the branch, or is `freshPrefix b σ` with `σ` on the branch, keeps `Inv`.
- `sat_addUnique_same`: if `SatBranch` holds via `m, f`, and every added `pf` has a prefix already on the branch and `SatPF m f pf`, then `SatBranch (b.addUnique adds)`.
- `freshPrefix_not_mem : Inv b → b.freshPrefix σ ∉ b.prefixes` (pigeonhole: `size + 1` distinct candidates can't all lie in a set of `size`; use `Std.TreeSet.length_toList`/`size` and `List.Nodup`).
- `freshPrefix_isChildOf : (b.freshPrefix σ).isChildOf σ = true`
- `closed_unsat : Inv b → b.isClosed = true → ¬ SatBranch b` (Prop 6.5, plus the `σ T ⊥` case)
- `mem_childrenOf : τ ∈ b.childrenOf σ ↔ τ ∈ b.prefixes ∧ τ.isChildOf σ = true`

- [ ] **Step 1:** Add the names to the audit; build fails.
- [ ] **Step 2:** Prove. `PrefixClosed` is what makes the fresh-child extension in Task 3 consistent (Review Focus 2).
- [ ] **Step 3:** Build passes. Commit: `Define satisfiable branches (B&D Defs 6.3-6.4) and prove closed branches unsatisfiable`.

### Task 3: Each K rule is sound

**Files:** Create `GamenProofs/Tableau/Rules.lean`; modify tests.

**Interfaces:** Consumes Task 2. Let `Sound r` mean: for every `b` with `Inv b ∧ SatBranch b` and `pf ∈ b.formulas.toList`, if `r pf b = .stack adds` then `SatBranch (b.addUnique adds)` and `Inv (b.addUnique adds)`; and if `r pf b = .split l r'` then `Inv` holds for both and `SatBranch` for at least one. Produces:
- `propositionalRule_sound`, `boxTrueRule_sound`, `diamondFalseRule_sound` (prefixes already used; `f` unchanged)
- `boxFalseRule_sound`, `diamondTrueRule_sound` (fresh child: extend `f` with `f' := Function.update`-style `fun τ => if τ = b.freshPrefix σ then v else f τ`, where `v` is the witness from `¬ Holds (□A)` or `Holds (◇A)`. `Interp` survives by `freshPrefix_not_mem` and `PrefixClosed`.)
- `futureRules_noRule`: the four `future…Rule`s return `.noRule` on basic `pf.formula`
- `tryRules_sound : (∀ r ∈ rs, Sound r) → Sound (tryRules rs)`; `tryPriority1_K_sound : Sound (tryPriority1 systemK)` (with the temporal rules handled by `futureRules_noRule` under `AllBasic`)

- [ ] **Step 1:** Audit names; build fails.
- [ ] **Step 2:** Prove (Tables 6.1–6.2; cite them per rule).
- [ ] **Step 3: Plant a bug.** Make `diamondFalseRule` add `pfTrue τ a`; confirm `diamondFalseRule_sound` fails; revert, and check `git diff Gamen/` is empty.
- [ ] **Step 4:** Commit: `Prove each K tableau rule preserves satisfiability (B&D Tables 6.1-6.2)`.

### Task 4: One expansion step is sound

**Files:** Create `GamenProofs/Tableau/Step.lean`; modify tests.

**Interfaces:** Consumes Task 3. Produces:
- A generic lemma for the `Id.run do for … do … return some …; return none` shape of `tryPriority1Pass`, `tryWitnessPass` and `tryBetaPass`: if the loop returns `some x`, then some iteration's body returned it. State it over `forIn` as elaborated: read the goal after `unfold`, the way `mkFrame`'s loop was handled in `GamenProofs/WellFormed.lean` (`forIn_ok_all`).
- `tryPriority1Pass_sound`, `tryBoxFalsePass_sound`, `tryDiamondTruePass_sound`, `tryWitnessPass_K` (`= none` for `systemK`), `tryBetaPass_sound`: each `some bs` result has `Inv` for every member, and `SatBranch b → ∃ b' ∈ bs, SatBranch b'`. Record updates (`scanStart`, `expanded`) leave `formulas`/`members`/`prefixes` unchanged: one `simp` lemma.
- `applyAllRules_K_sound : Inv b → (∀ b' ∈ applyAllRules systemK b, Inv b') ∧ (SatBranch b → ∃ b' ∈ applyAllRules systemK b, SatBranch b')`

- [ ] **Step 1:** Audit names; build fails.
- [ ] **Step 2:** Prove. If the elaborated `for` with early `return` resists after real effort, stop and ask Brian about a behavior-preserving rewrite of the pass (Global Constraints) rather than working around it.
- [ ] **Step 3:** Commit: `Prove one tableau expansion step preserves satisfiability`.

### Task 5: Soundness (Theorem 6.6, Corollary 6.7)

**Files:** Create `GamenProofs/Tableau/Soundness.lean`; modify tests, `GamenProofs/README.md`.

**Interfaces:** Consumes Tasks 2 and 4. Produces:
- `go_sound`: for `buildTableau.go`, if every branch in the list has `Inv` and some branch has `SatBranch`, the result is not `.closed`. By induction on fuel; list facts for `set`, `take ++ nbs ++ drop`, and `findExpandableBranch` returning an index whose element is the branch.
- `buildTableau_K_sound : Inv (Branch.ofList as) → SatBranch (Branch.ofList as) → buildTableau systemK n as ≠ .closed` (Theorem 6.6)
- `tableauProves_K_sound (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true) (h : tableauProves systemK n ps c = .definitely true) : ∀ (m : Model) (w : World), (∀ p ∈ ps, Holds m w p) → Holds m w c` (Cor 6.7)
- `tableauConsistent_K_sound`: `= .definitely false` implies no `m, w` makes every formula hold
- `tableauProves_K_entails`: the same conclusion for the executable `entails m ps c = .ok true`, on well-formed models (Def 1.23, via `GamenProofs.satisfies_correct` and `allM_correct`)

- [ ] **Step 1:** Audit names; build fails.
- [ ] **Step 2:** Prove.
- [ ] **Step 3: Plant a bug.** Make `Branch.childrenOf` return all prefixes (drop the `isChildOf` filter); confirm a proof fails; revert.
- [ ] **Step 4:** `lake build`, `lake test` pass. Commit: `Prove the K tableau prover sound (B&D Theorem 6.6, Corollary 6.7)`.

### Task 6: Record

**Files:** Create `docs/assessment/tableau-soundness-k-<date>.md`: what's proved, which invariants were needed (and whether B&D's proof silently relies on prefix-closure), how much Task 1 cost, and the next step (Props 6.10–6.14 for the other systems; `systemKDt`, which `gamen-validate`'s consistency check uses; completeness). Update the `GamenProofs/README.md` table.

- [ ] **Step 1:** Write both; commit `Record K tableau soundness`.

## Out of scope

Completeness (Theorem 6.19); systems beyond K; temporal and doxastic rules (`systemKDt`); the blocking, fuel and saturation machinery (irrelevant to soundness).
