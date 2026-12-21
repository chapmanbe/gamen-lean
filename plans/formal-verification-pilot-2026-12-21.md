# Formal-verification pilot (basic modal logic K) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove, in Lean, that gamen-lean's executable model checker implements B&D Definition 1.7 on the basic modal language, that `toNNF` preserves truth, and that the frame-correspondence results of B&D §2.2–2.4 hold for it.

**Architecture:** A new Prop-level library `GamenProofs/` (modeled on `DclegProofs/`) imports `Gamen` and states a proof-only specification `Holds` written straight from B&D Def 1.7. One bridge theorem says `satisfies` agrees with `Holds` on well-formed models; every later result is proved on `Holds` (easy) and transferred to the executable code through the bridge. This is the "slow reference + proved-equivalent fast version" pattern from Sorensen's talk (`notes/talk-sorensen-lean-more-than-proof-language-transcript.txt`, ~18:00–20:40), with B&D as the reference.

**Tech Stack:** Lean 4.34.0, `Std.TreeSet`/`Std.TreeMap` lemmas from core Std. No Mathlib (same rule as `DclegProofs`).

**Spec:** This conversation's decision (2026-12-21) plus B&D, edition pinned in `notes/bd-edition.md` (SHA-256 checked 2026-12-21: matches). Cited items, read from `notes/bd-screen.pdf` via `pdftotext`:
- Def 1.2 basic language: ⊥, p, ¬, ∧, ∨, →, □, ◇. Def 1.3: `A ↔ B` abbreviates `(A → B) ∧ (B → A)`.
- Def 1.7 truth at a world (clauses 1–8). Def 1.9 truth in a model. Def 1.11 validity.
- Prop 1.19: schema K valid. Prop 1.13: if A valid then □A valid.
- Theorem 2.1: if R has the property on the left of Table 2.1, every instance of the formula on the right is true in M. Table 2.1 ("Five correspondence facts"): D serial `□p → ◇p`; T reflexive `□p → p`; B symmetric `p → □◇p`; 4 transitive `□p → □□p`; 5 euclidean `◇p → □◇p`.
- Def 2.4 validity in a frame (every model based on F). Theorem 2.6: if the Table 2.1 formula is valid in F, F has the property (proofs build specific valuations; follow them).

## Global Constraints

- No `sorry`, no `native_decide`, no `partial def` in `GamenProofs/`.
- Every theorem is listed in `Tests/GamenProofs.lean` under `#assert_kernel_only` (allowlist: `propext`, `Quot.sound`, `Classical.choice`).
- Library code in `Gamen/` is **not changed** by this pilot. If a proof reveals a bug, stop, file it on gamen-lean (`gh issue create -R chapmanbe/gamen-lean`), and fix it as a separate change with a test.
- Cite B&D numbers in docstrings exactly as listed under **Spec**.
- American English in all prose.

## Review Focus

1. **Worlds outside the world set.** `satisfies` throws when `w ∉ m.frame.worlds`, and `.box`/`.diamond` recurse into `accessible w`. The bridge needs `WellFormed m` (successors of worlds are worlds). Expected: `mkFrame`/`mkModel` always produce well-formed models (Task 2 proves it), so the hypothesis is never a hidden gap for real callers.
2. **Non-basic operators.** `satisfies` throws on `.knowledge`, `.stit`, …, and evaluates temporal operators. The bridge is stated only for `isBasic f = true`; a test (Task 1) checks `isBasic` rejects `.futureBox`, `.knowledge`, `.stit`.
3. **Atoms missing from the valuation.** `valuation.getD a ∅`: a missing atom is false everywhere. `Holds` must use the same `getD` so the spec agrees (Task 1 spec clause; covered by the bridge).
4. **`iff` evaluates both sides.** No short-circuit there; harmless for the bridge since basic formulas never error, but the `Holds` clause must be Def 1.3's abbreviation, proved equal to `↔` (Task 1 lemma `holds_iff_abbrev`).
5. **Schema instances, not just `p`.** Theorem 2.1 is about *every instance*; Task 4 states it for arbitrary basic `A`, not the atom `p`.

---

### Task 1: The specification and the bridge theorem

**Files:**
- Create: `GamenProofs/Spec.lean`, `GamenProofs/Bridge.lean`, `GamenProofs.lean` (root, imports all), `GamenProofs/README.md`
- Modify: `lakefile.toml` (add `[[lean_lib]] name = "GamenProofs"`, globs `["GamenProofs.+"]`, add to `defaultTargets`)
- Create: `Tests/GamenProofs.lean`; Modify: `Tests/Main.lean` (add `import Tests.GamenProofs` next to `import Tests.DclegProofs`)

**Interfaces (Produces):**
- `Gamen.Formula.isBasic : Formula → Bool` (true exactly on Def 1.2 constructors plus `.iff`)
- `GamenProofs.WellFormed (m : Model) : Prop := ∀ w v, w ∈ m.frame.worlds → v ∈ m.frame.accessible w → v ∈ m.frame.worlds`
- `GamenProofs.Holds (m : Model) (w : World) : Formula → Prop`, one clause per Def 1.7 item; atom: `w ∈ m.valuation.getD a ∅`; box: `∀ v, v ∈ m.frame.accessible w → Holds m v g`; iff: `(Holds l → Holds r) ∧ (Holds r → Holds l)` (Def 1.3); any non-basic constructor: `False`.
- `theorem satisfies_correct (hwf : WellFormed m) (hw : w ∈ m.frame.worlds) (hb : f.isBasic = true) : ∃ b, satisfies m w f = .ok b ∧ (b = true ↔ Holds m w f)`
- `theorem satisfies_eq_true_iff` (same hypotheses): `satisfies m w f = .ok true ↔ Holds m w f`
- `theorem isTrueIn_correct (hwf) (hb) : ∃ b, isTrueIn m f = .ok b ∧ (b = true ↔ ∀ w ∈ m.frame.worlds, Holds m w f)` (Def 1.9)

- [ ] **Step 1:** Write `Tests/GamenProofs.lean` with `#assert_kernel_only satisfies_correct satisfies_eq_true_iff isTrueIn_correct holds_iff_abbrev`, plus `#guard` checks: `isBasic` is true on `□(p → ◇q)` and on `p ↔ q`, false on `.futureBox p`, `.knowledge "a" p`, `.stit "a" p`.
- [ ] **Step 2:** `lake build Tests` — expect failure: unknown identifiers.
- [ ] **Step 3:** Write `Spec.lean` (`isBasic`, `WellFormed`, `Holds`, `holds_iff_abbrev : Holds m w (.iff l r) ↔ (Holds m w l ↔ Holds m w r)`). Write `Bridge.lean`: prove helper lemmas `allM_correct`/`anyM_correct` for `List.allM`/`anyM` in `Except String` (each element yields `.ok b` with `b ↔ P x` ⇒ the fold yields `.ok b` with `b ↔ ∀/∃`), then `satisfies_correct` by induction on `f` (unfold `satisfies`; use `Std.TreeSet.mem_toList` and `contains`↔`∈`). Then the two corollaries.
- [ ] **Step 4:** `lake build GamenProofs Tests && lake test` — expect PASS.
- [ ] **Step 5: Plant a bug.** Temporarily change `.diamond`'s `anyM` to `allM` in `Gamen/Semantics.lean`; confirm `lake build GamenProofs` fails in `satisfies_correct`; revert (`git diff Gamen/` must be empty).
- [ ] **Step 6:** Commit: `Add GamenProofs: B&D Def 1.7 spec and proof that satisfies implements it`.

### Task 2: Constructed models are well formed

**Files:** Create `GamenProofs/WellFormed.lean`; Modify `Tests/GamenProofs.lean`, `GamenProofs.lean`.

**Interfaces:** Consumes `WellFormed`. Produces:
- `theorem mkFrame_wellFormed (h : mkFrame ws rels = .ok fr) : ∀ w v, v ∈ fr.accessible w → v ∈ fr.worlds` (stronger: no `w ∈ worlds` premise)
- `theorem mkModel_wellFormed (h : mkFrame ws rels = .ok fr) : WellFormed (mkModel fr vals)`

- [ ] **Step 1:** Add both names to `#assert_kernel_only`; build fails.
- [ ] **Step 2:** Prove: the `for` loop succeeding gives `∀ e ∈ rels, src ∈ set ∧ dst ∈ set`; invariant on the `foldl` of `TreeMap.insert`: every successor in the map is some `dst` of `rels`.
- [ ] **Step 3:** `lake build GamenProofs Tests` PASS; commit `Prove mkFrame builds well-formed frames`.

### Task 3: `toNNF` preserves truth

**Files:** Create `GamenProofs/NNF.lean`; Modify tests, root.

**Interfaces:** Consumes `Holds`, `satisfies_correct`. Produces:
- `theorem isBasic_toNNF (hb : f.isBasic = true) : f.toNNF.isBasic = true` and same for `pushNeg`
- `theorem holds_toNNF (hb) : Holds m w f.toNNF ↔ Holds m w f` and `theorem holds_pushNeg (hb) : Holds m w f.pushNeg ↔ ¬ Holds m w f` (mutual / joint induction; classical for `¬¬`)
- `theorem satisfies_toNNF (hwf) (hw) (hb) : satisfies m w f.toNNF = satisfies m w f`

- [ ] **Step 1:** Add names to `#assert_kernel_only`; build fails.
- [ ] **Step 2:** Prove (B&D Prop 1.8 is the □/◇ duality used in the `pushNeg` box/diamond cases; cite it).
- [ ] **Step 3:** Build + `lake test` PASS. In `Tests/Main.lean` near line 317, add a comment that the basic-fragment case of the `toNNF` property is now proved (`GamenProofs.satisfies_toNNF`); keep the property test (it still covers non-basic operators).
- [ ] **Step 4:** Commit `Prove toNNF preserves truth on the basic modal language`.

### Task 4: Validity results: Prop 1.19, Prop 1.13, Theorem 2.1, Theorem 2.6

**Files:** Create `GamenProofs/Correspondence.lean`; Modify tests, root.

**Interfaces:** Produces Prop-level relation properties on a model's frame, quantified over `fr.worlds` like `Kripke.reflexiveOn` (`SerialP`, `ReflexiveP`, `SymmetricP`, `TransitiveP`, `EuclideanP : Frame → Prop`), and:
- `theorem isReflexive_iff : isReflexive fr = true ↔ ReflexiveP fr`, and likewise for `isSerial`, `isSymmetric`, `isTransitive`, `isEuclidean` (link to `FrameProperties`)
- `theorem k_valid` (Prop 1.19) and `theorem necessitation` (Prop 1.13) on `Holds`, for basic `A B`
- `theorem table21_D/T/B/four/five` (Theorem 2.1): property ⇒ `∀ w ∈ worlds, Holds m w (instance with arbitrary basic A)`
- `ValidInFrame (fr : Frame) (f : Formula) : Prop := ∀ val, WellFormed ⟨fr, val⟩ → ∀ w ∈ fr.worlds, Holds ⟨fr, val⟩ w f` (Def 2.4)
- `theorem thm26_D/T/B/four/five` (Theorem 2.6): `(∀ w v, v ∈ fr.accessible w → v ∈ fr.worlds) → ValidInFrame fr (formula with atom p) → property`. Valuations follow B&D's proofs (T: `V(p) = accessible w`; 4: `V(p) = accessible u`; B, 5: worlds filtered by "not R…").
- One executable corollary: `theorem satisfies_T (hwf) (hw) (hb) (h : isReflexive m.frame = true) : satisfies m w (.implies (.box A) A) = .ok true`

- [ ] **Step 1:** Add names to `#assert_kernel_only`; build fails.
- [ ] **Step 2:** Prove; `lake build GamenProofs Tests && lake test` PASS.
- [ ] **Step 3: Plant a bug.** Temporarily make `isReflexive` always `true`; confirm `isReflexive_iff` fails; revert.
- [ ] **Step 4:** Commit `Prove B&D Prop 1.19, 1.13 and Theorems 2.1 and 2.6 for the model checker`.

### Task 5: Record

**Files:** Create `docs/assessment/formal-verification-pilot-2026-12-21.md` (dated record: what was proved, what it cost, which hypotheses were needed, any bugs found, recommendation for the tableau soundness/completeness proof). Update `GamenProofs/README.md` (theorem list, B&D map). Modify `PORTING.md` only if it lists proofs.

- [ ] **Step 1:** Write both; `lake build` and `lake test` PASS.
- [ ] **Step 2:** Commit `Record the formal-verification pilot`.

## Out of scope (next plans, if the pilot goes well)

Tableau soundness and completeness for K (and T, S4, …) against `Holds`; temporal operators; STIT/deontic provers; `gamen-validate` JSON layer (stays under `compare.py`).
