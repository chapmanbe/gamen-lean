import GamenProofs.Spec
import GamenProofs.Order

/-!
# GamenProofs.Tableau.Branch

Satisfiable tableau branches (B&D Definitions 6.3–6.4) for the prefixed
tableaux of `Gamen.Tableau`, the invariants every branch the prover
builds keeps, and the facts about `Branch` operations the soundness proof
needs: `ofList`, `append`, `addUnique`, `freshPrefix`, `childrenOf` and
`isClosed` (Proposition 6.5).

A `Branch` stores its formulas three ways: the `formulas` array, a
`members` set, and the set of `prefixes`. Satisfiability is defined on
the array, with the prefix set P(Γ) of Definition 6.4 read off it
(`OnBranch`); `Coherent` says the two sets agree with the array.

`PrefixClosed` (every prefix other than the root has its parent on the
branch) is not in B&D, but their proof of Theorem 6.6 needs it: when □F
or ◇T adds a fresh child σ.n, extending the interpretation to σ.n would
break Definition 6.3 if some σ.n.k were already on the branch.
-/

namespace GamenProofs

open Gamen

/-- The prefixes occurring on the branch: P(Γ) of B&D Definition 6.4. -/
def OnBranch (b : Branch) (σ : Prefix) : Prop := ∃ pf ∈ b.formulas.toList, pf.pfx = σ

/-- B&D Definition 6.3: `f` interprets the prefixes satisfying `P` in `m`
when every child is sent to a successor of its parent's world. -/
def Interp (m : Model) (P : Prefix → Prop) (f : Prefix → World) : Prop :=
  ∀ σ τ, P σ → P τ → τ.isChildOf σ = true → f τ ∈ m.frame.accessible (f σ)

/-- B&D Definition 6.3: M satisfies σ T A (σ F A) under `f` when A is true
(false) at `f σ`. -/
def SatPF (m : Model) (f : Prefix → World) (pf : PrefixedFormula) : Prop :=
  match pf.sign with
  | .T => Holds m (f pf.pfx) pf.formula
  | .F => ¬ Holds m (f pf.pfx) pf.formula

/-- M, f ⊩ Γ for the branch's formulas (B&D Definition 6.4). -/
def SatWith (m : Model) (f : Prefix → World) (b : Branch) : Prop :=
  Interp m (OnBranch b) f ∧ ∀ pf ∈ b.formulas.toList, SatPF m f pf

/-- The branch is satisfiable (B&D Definition 6.4). -/
def SatBranch (b : Branch) : Prop := ∃ m f, SatWith m f b

/-- A class of models for B&D §6.6 ("a rule is sound for a class of
models"): a condition `C` on models, and a condition `Q` on the worlds an
interpretation may use, closed under successors in models of the class.
`Q` is needed because the pilot's frame properties (`ReflexiveP` …) hold
only on `fr.worlds`, while an interpretation may send a prefix anywhere. -/
structure SemClass where
  C : Model → Prop
  Q : Model → World → Prop
  closed : ∀ m, C m → ∀ w v, Q m w → v ∈ m.frame.accessible w → Q m v

/-- The branch is satisfiable in a model of class `S`, by an
interpretation that uses only `Q`-worlds. -/
def SatIn (S : SemClass) (b : Branch) : Prop :=
  ∃ m f, S.C m ∧ (∀ σ, OnBranch b σ → S.Q m (f σ)) ∧ SatWith m f b

/-- All models, all worlds: the class of the K theorems. -/
def kClass : SemClass := ⟨fun _ => True, fun _ _ => True, fun _ _ _ _ _ _ => trivial⟩

theorem kClass_satIn_iff {b : Branch} : SatIn kClass b ↔ SatBranch b :=
  ⟨fun ⟨m, f, _, _, hs⟩ => ⟨m, f, hs⟩, fun ⟨m, f, hs⟩ => ⟨m, f, trivial, fun _ _ => trivial, hs⟩⟩

/-- The `members` and `prefixes` sets agree with the `formulas` array. -/
def Coherent (b : Branch) : Prop :=
  (∀ pf, pf ∈ b.members ↔ pf ∈ b.formulas.toList) ∧ (∀ σ, σ ∈ b.prefixes ↔ OnBranch b σ)

/-- `ν` is a non-empty path whose parent, if it has one, satisfies `P`. -/
def PrefixOK (P : Prefix → Prop) (ν : Prefix) : Prop :=
  ν.path ≠ [] ∧ (2 ≤ ν.path.length → P ⟨ν.path.dropLast⟩)

def PrefixClosed (b : Branch) : Prop := ∀ σ, OnBranch b σ → PrefixOK (OnBranch b) σ

def AllBasic (b : Branch) : Prop := ∀ pf ∈ b.formulas.toList, pf.formula.isBasic = true

/-- The invariants every branch the prover builds keeps. -/
def Inv (b : Branch) : Prop := Coherent b ∧ PrefixClosed b ∧ AllBasic b

theorem prefixOK_mono {P Q : Prefix → Prop} (h : ∀ σ, P σ → Q σ) {ν : Prefix} :
    PrefixOK P ν → PrefixOK Q ν := fun ⟨a, b⟩ => ⟨a, fun hl => h _ (b hl)⟩

theorem interp_congr {m : Model} {P Q : Prefix → Prop} {f : Prefix → World}
    (h : ∀ σ, Q σ → P σ) : Interp m P f → Interp m Q f :=
  fun hi σ τ hσ hτ hc => hi σ τ (h σ hσ) (h τ hτ) hc

-- --------------------------------------------------------------------
-- append
-- --------------------------------------------------------------------

theorem formulas_append {b : Branch} {pf : PrefixedFormula} :
    (b.append pf).formulas.toList = b.formulas.toList ++ [pf] := by
  simp [Branch.append, Array.toList_push]

theorem mem_append {b : Branch} {pf x : PrefixedFormula} :
    x ∈ (b.append pf).formulas.toList ↔ x ∈ b.formulas.toList ∨ x = pf := by
  simp [formulas_append]

theorem onBranch_append {b : Branch} {pf : PrefixedFormula} {σ : Prefix} :
    OnBranch (b.append pf) σ ↔ OnBranch b σ ∨ pf.pfx = σ := by
  simp only [OnBranch, mem_append]
  constructor
  · rintro ⟨x, hx | rfl, rfl⟩
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr rfl
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact ⟨x, .inl hx, rfl⟩
    · exact ⟨pf, .inr rfl, rfl⟩

theorem coherent_append {b : Branch} {pf : PrefixedFormula} (h : Coherent b) :
    Coherent (b.append pf) := by
  constructor
  · intro x
    show x ∈ b.members.insert pf ↔ x ∈ (b.append pf).formulas.toList
    rw [mem_append, Std.TreeSet.mem_insert, pf_compare_eq_iff, h.1 x]
    exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩
  · intro σ
    show σ ∈ b.prefixes.insert pf.pfx ↔ OnBranch (b.append pf) σ
    rw [onBranch_append, Std.TreeSet.mem_insert, prefix_compare_eq_iff, h.2 σ]
    exact ⟨fun h => h.elim .inr .inl, fun h => h.elim .inr .inl⟩

theorem inv_append {b : Branch} {pf : PrefixedFormula} (h : Inv b)
    (hb : pf.formula.isBasic = true) (hok : PrefixOK (OnBranch b) pf.pfx) :
    Inv (b.append pf) := by
  obtain ⟨hc, hp, ha⟩ := h
  have mono : ∀ σ, OnBranch b σ → OnBranch (b.append pf) σ :=
    fun σ hσ => onBranch_append.mpr (.inl hσ)
  refine ⟨coherent_append hc, ?_, ?_⟩
  · intro σ hσ
    rcases onBranch_append.mp hσ with hσ | rfl
    · exact prefixOK_mono mono (hp σ hσ)
    · exact prefixOK_mono mono hok
  · intro x hx
    rcases mem_append.mp hx with hx | rfl
    · exact ha x hx
    · exact hb

-- --------------------------------------------------------------------
-- addUnique
-- --------------------------------------------------------------------

theorem contains_iff_mem_formulas {b : Branch} (h : Coherent b) {pf : PrefixedFormula} :
    b.contains pf = true ↔ pf ∈ b.formulas.toList := by
  rw [Branch.contains, Std.TreeSet.contains_iff_mem, h.1]

/-- `addUnique` keeps the invariants, and its formulas are the old ones
plus the additions. -/
theorem addUnique_spec :
    ∀ {adds : List PrefixedFormula} {b : Branch}, Inv b →
      (∀ pf ∈ adds, pf.formula.isBasic = true ∧ PrefixOK (OnBranch b) pf.pfx) →
      Inv (b.addUnique adds) ∧
      ∀ x, x ∈ (b.addUnique adds).formulas.toList ↔ x ∈ b.formulas.toList ∨ x ∈ adds
  | [], b, h, _ => ⟨h, by simp [Branch.addUnique]⟩
  | pf :: rest, b, h, hadds => by
    have hpf := hadds pf (by simp)
    let b' := if b.contains pf then b else b.append pf
    have hb'mem : ∀ x, x ∈ b'.formulas.toList ↔ x ∈ b.formulas.toList ∨ x = pf := by
      intro x
      by_cases hc : b.contains pf = true
      · simp only [b', hc, ite_true]
        have := (contains_iff_mem_formulas h.1).mp hc
        constructor
        · exact .inl
        · rintro (hx | rfl) <;> assumption
      · simp only [b', hc]; exact mem_append
    have hinv' : Inv b' := by
      by_cases hc : b.contains pf = true
      · simp only [b', hc, ite_true]; exact h
      · simp only [b', hc]; exact inv_append h hpf.1 hpf.2
    have mono : ∀ σ, OnBranch b σ → OnBranch b' σ := fun σ ⟨x, hx, e⟩ =>
      ⟨x, (hb'mem x).mpr (.inl hx), e⟩
    have ih := addUnique_spec (adds := rest) (b := b') hinv' fun x hx =>
      ⟨(hadds x (by simp [hx])).1, prefixOK_mono mono (hadds x (by simp [hx])).2⟩
    have hfold : b.addUnique (pf :: rest) = b'.addUnique rest := by
      simp only [Branch.addUnique, List.foldl_cons, b']
    rw [hfold]
    refine ⟨ih.1, fun x => ?_⟩
    rw [ih.2 x, hb'mem x]
    simp only [List.mem_cons]
    constructor
    · rintro ((hx | rfl) | hx) <;> simp_all
    · rintro (hx | rfl | hx) <;> simp_all

/-- Adding formulas at prefixes already on the branch, all satisfied by
the same `m` and `f`, keeps the branch satisfied by them. -/
theorem satWith_addUnique_same {m : Model} {f : Prefix → World} {b : Branch}
    {adds : List PrefixedFormula} (h : Inv b) (hs : SatWith m f b)
    (hadds : ∀ pf ∈ adds, OnBranch b pf.pfx ∧ pf.formula.isBasic = true ∧ SatPF m f pf) :
    Inv (b.addUnique adds) ∧ SatWith m f (b.addUnique adds) := by
  have spec := addUnique_spec h fun pf hpf =>
    ⟨(hadds pf hpf).2.1, h.2.1 _ (hadds pf hpf).1⟩
  refine ⟨spec.1, ?_, ?_⟩
  · refine interp_congr ?_ hs.1
    rintro σ ⟨x, hx, rfl⟩
    rcases (spec.2 x).mp hx with hx | hx
    · exact ⟨x, hx, rfl⟩
    · exact (hadds x hx).1
  · intro x hx
    rcases (spec.2 x).mp hx with hx | hx
    · exact hs.2 x hx
    · exact (hadds x hx).2.2

/-- Adding formulas at prefixes already on the branch adds no prefixes. -/
theorem onBranch_addUnique_same {b : Branch} {adds : List PrefixedFormula} (h : Inv b)
    (hadds : ∀ pf ∈ adds, OnBranch b pf.pfx ∧ pf.formula.isBasic = true) {σ : Prefix}
    (hσ : OnBranch (b.addUnique adds) σ) : OnBranch b σ := by
  have spec := addUnique_spec h fun pf hpf => ⟨(hadds pf hpf).2, h.2.1 _ (hadds pf hpf).1⟩
  obtain ⟨x, hx, rfl⟩ := hσ
  rcases (spec.2 x).mp hx with hx | hx
  · exact ⟨x, hx, rfl⟩
  · exact (hadds x hx).1

-- --------------------------------------------------------------------
-- Prefixes: children, fresh prefixes
-- --------------------------------------------------------------------

theorem isChildOf_iff {τ σ : Prefix} :
    τ.isChildOf σ = true ↔ τ.path.length = σ.path.length + 1 ∧ τ.path.dropLast = σ.path := by
  simp [Prefix.isChildOf, Prefix.length]

theorem extend_isChildOf {σ : Prefix} {n : Nat} : (σ.extend n).isChildOf σ = true := by
  simp [isChildOf_iff, Prefix.extend]

theorem mem_childrenOf {b : Branch} {σ τ : Prefix} :
    τ ∈ b.childrenOf σ ↔ τ ∈ b.prefixes ∧ τ.isChildOf σ = true := by
  simp [Branch.childrenOf, Std.TreeSet.mem_toList]

/-- `freshPrefix`, with its `let` unfolded. -/
theorem freshPrefix_def (b : Branch) (σ : Prefix) : b.freshPrefix σ =
    (((List.range (b.prefixes.size + 1)).map (σ.extend ·.succ)).find?
      (!b.prefixes.contains ·)).getD (σ.extend (b.prefixes.size + 1)) := rfl

theorem freshPrefix_eq (b : Branch) (σ : Prefix) : ∃ n, b.freshPrefix σ = σ.extend n := by
  rw [freshPrefix_def]
  cases hf : (((List.range (b.prefixes.size + 1)).map (σ.extend ·.succ)).find?
      (!b.prefixes.contains ·)) with
  | none => exact ⟨_, rfl⟩
  | some c =>
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    exact ⟨_, rfl⟩

theorem freshPrefix_isChildOf (b : Branch) (σ : Prefix) : (b.freshPrefix σ).isChildOf σ = true := by
  obtain ⟨n, hn⟩ := freshPrefix_eq b σ
  rw [hn]; exact extend_isChildOf

theorem extend_inj {σ : Prefix} {m n : Nat} (h : σ.extend m = σ.extend n) : m = n := by
  simp [Prefix.extend] at h; exact h

/-- The fresh prefix is not already in use (the fallback never fires: the
`size + 1` candidates are distinct, so they can't all be in a set of
`size`). -/
theorem freshPrefix_not_mem (b : Branch) (σ : Prefix) : b.freshPrefix σ ∉ b.prefixes := by
  rw [freshPrefix_def]
  cases hf : (((List.range (b.prefixes.size + 1)).map (σ.extend ·.succ)).find?
      (!b.prefixes.contains ·)) with
  | some c =>
    have hc := List.find?_some hf
    intro hm
    have := Std.TreeSet.contains_iff_mem.mpr hm
    simp_all
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    have hsub : ((List.range (b.prefixes.size + 1)).map (σ.extend ·.succ)) ⊆
        b.prefixes.toList := by
      intro x hx
      have := hf x hx
      simp only [Bool.not_eq_true'] at this
      exact Std.TreeSet.mem_toList.mpr (Std.TreeSet.contains_iff_mem.mp (by simpa using this))
    have hnd : ((List.range (b.prefixes.size + 1)).map (σ.extend ·.succ)).Nodup := by
      apply List.Pairwise.map _ _ List.nodup_range
      intro a c hac heq; exact hac (Nat.succ_inj.mp (extend_inj heq))
    have := hnd.length_le_of_subset hsub
    simp [Std.TreeSet.length_toList] at this
    omega

theorem fresh_prefixOK {b : Branch} {σ : Prefix} (hσ : OnBranch b σ) :
    PrefixOK (OnBranch b) (b.freshPrefix σ) := by
  obtain ⟨n, hn⟩ := freshPrefix_eq b σ
  rw [hn]
  refine ⟨by simp [Prefix.extend], fun _ => ?_⟩
  simpa [Prefix.extend] using hσ

theorem fresh_not_onBranch {b : Branch} (h : Inv b) (σ : Prefix) :
    ¬ OnBranch b (b.freshPrefix σ) := fun hon =>
  freshPrefix_not_mem b σ ((h.1.2 _).mpr hon)

-- --------------------------------------------------------------------
-- Closed branches (Proposition 6.5)
-- --------------------------------------------------------------------

/-- B&D Proposition 6.5, plus the `σ T ⊥` closure condition gamen-hs adds:
a closed branch is not satisfiable. -/
theorem closed_unsat {b : Branch} (h : Inv b) (hc : b.isClosed = true) : ¬ SatBranch b := by
  rintro ⟨m, f, -, hs⟩
  unfold Branch.isClosed at hc
  rw [Array.any_eq_true'] at hc
  obtain ⟨pf, hmem, hp⟩ := hc
  have hmem' : pf ∈ b.formulas.toList := Array.mem_toList_iff.mpr hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, sign_beq_iff, formula_beq_iff] at hp
  obtain ⟨hT, hbot | hF⟩ := hp
  · have := hs pf hmem'
    simp only [SatPF, hT, hbot] at this
    exact this
  · have hFmem := (contains_iff_mem_formulas h.1).mp hF
    have h1 := hs pf hmem'
    have h2 := hs _ hFmem
    simp only [SatPF, hT] at h1 h2
    exact h2 h1

theorem closed_unsatIn {S : SemClass} {b : Branch} (h : Inv b) (hc : b.isClosed = true) :
    ¬ SatIn S b := fun ⟨m, f, _, _, hs⟩ => closed_unsat h hc ⟨m, f, hs⟩

-- --------------------------------------------------------------------
-- The starting branch
-- --------------------------------------------------------------------

theorem mem_ofList_formulas {pfs : List PrefixedFormula} {x : PrefixedFormula} :
    x ∈ (Branch.ofList pfs).formulas.toList ↔ x ∈ pfs := by
  simp [Branch.ofList]

theorem inv_ofList {pfs : List PrefixedFormula} (hroot : ∀ pf ∈ pfs, pf.pfx = .root)
    (hb : ∀ pf ∈ pfs, pf.formula.isBasic = true) : Inv (Branch.ofList pfs) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp [Branch.ofList, Std.TreeSet.mem_ofList]
  · intro σ
    simp [Branch.ofList, Std.TreeSet.mem_ofList, OnBranch]
  · rintro σ ⟨x, hx, rfl⟩
    rw [hroot x (mem_ofList_formulas.mp hx)]
    exact ⟨by simp [Prefix.root], fun hl => by simp [Prefix.root] at hl⟩
  · intro x hx; exact hb x (mem_ofList_formulas.mp hx)

/-- B&D Corollary 6.7's interpretation `f(1) = w`. -/
theorem satWith_ofList_root {m : Model} {w : World} {pfs : List PrefixedFormula}
    (hroot : ∀ pf ∈ pfs, pf.pfx = .root) (hs : ∀ pf ∈ pfs, SatPF m (fun _ => w) pf) :
    SatWith m (fun _ => w) (Branch.ofList pfs) := by
  refine ⟨?_, fun x hx => hs x (mem_ofList_formulas.mp hx)⟩
  rintro σ τ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hc
  rw [hroot x (mem_ofList_formulas.mp hx), hroot y (mem_ofList_formulas.mp hy)] at hc
  simp [isChildOf_iff, Prefix.root] at hc

end GamenProofs
