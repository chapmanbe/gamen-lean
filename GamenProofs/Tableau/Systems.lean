import GamenProofs.Tableau.Soundness
import GamenProofs.Correspondence

/-!
# GamenProofs.Tableau.Systems

Soundness of the extra modal rules of B&D Table 6.3 for the frame classes
of Propositions 6.10–6.14, and of the provers built from them (Table 6.4):
`systemKT`, `systemKD`, `systemK4`, `systemKB` (KTB), `systemS4`,
`systemS5`.

A frame class is a `SemClass` whose models are well formed and have the
frame property, and whose interpretations use only the model's worlds:
the pilot's frame properties (`ReflexiveP` …) hold only on `fr.worlds`.
Well-formedness keeps a fresh child's world inside `worlds`.
-/

namespace GamenProofs

open Gamen

/-- Well-formed models whose frame has property `P`; interpretations use
only the model's worlds. -/
def frameClass (P : Frame → Prop) : SemClass where
  C m := WellFormed m ∧ P m.frame
  Q m w := w ∈ m.frame.worlds
  closed _ hC w v hw hv := hC.1 w v hw hv

/-- On worlds, reflexive and euclidean give symmetric (for S5's B rules,
which Table 6.4 does not list). -/
theorem symmetric_of_refl_eucl {fr : Frame} (hr : ReflexiveP fr) (he : EuclideanP fr) :
    SymmetricP fr :=
  fun w hw v hv => he w hw v hv w (hr w hw)

/-- One addition at a prefix already on the branch. -/
theorem single_same {S : SemClass} {b : Branch} {pf x : PrefixedFormula} (h : Inv b)
    (hmem : pf ∈ b.formulas.toList) (hon : OnBranch b x.pfx) (hb : x.formula.isBasic = true)
    (hsat : ∀ m f, S.C m → (∀ σ, OnBranch b σ → S.Q m (f σ)) → Interp m (OnBranch b) f →
      SatPF m f pf → SatPF m f x) :
    Inv (b.addUnique [x]) ∧ (SatIn S b → SatIn S (b.addUnique [x])) :=
  stack_same h hmem
    (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact ⟨hon, hb⟩)
    (fun m f hC hQ hi hp y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact hsat m f hC hQ hi hp)

/-- The body of the private `Gamen.parentOf?` (reach it by `change`): when
it returns `σ`, `σn` is a child of `σ`. -/
theorem parentOf_spec {σn σ : Prefix}
    (h : (if σn.length < 2 then none else some ⟨σn.path.dropLast⟩) = some σ) :
    σn.isChildOf σ = true ∧ σ = ⟨σn.path.dropLast⟩ ∧ 2 ≤ σn.path.length := by
  by_cases hl : σn.length < 2
  · simp [hl] at h
  · simp only [hl, ite_false, Option.some.injEq] at h
    subst h
    have hl' : 2 ≤ σn.path.length := by simp [Prefix.length] at hl; omega
    refine ⟨isChildOf_iff.mpr ⟨by simp; omega, rfl⟩, rfl, hl'⟩

/-- The parent of a prefix on the branch is on the branch (`PrefixClosed`). -/
theorem parent_onBranch {b : Branch} (h : Inv b) {σn : Prefix} (hon : OnBranch b σn)
    (hl : 2 ≤ σn.path.length) : OnBranch b ⟨σn.path.dropLast⟩ :=
  (h.2.1 σn hon).2 hl

-- --------------------------------------------------------------------
-- Proposition 6.10: T□, T◇ (reflexive)
-- --------------------------------------------------------------------

theorem tBoxRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → ReflexiveP fr) :
    SoundIn (frameClass P) tBoxRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [tBoxRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      simp only [Formula.isBasic] at hb
      exact single_same h hmem hon hb fun m f hC hQ _ hp => hp _ (hP _ hC.2 _ (hQ σ hon))
  · cases s <;> cases a <;> simp only [tBoxRule, reduceCtorEq] at hr
    split at hr <;> cases hr

theorem tDiamondRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → ReflexiveP fr) :
    SoundIn (frameClass P) tDiamondRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [tDiamondRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      simp only [Formula.isBasic] at hb
      exact single_same h hmem hon hb fun m f hC hQ _ hp ha =>
        hp ⟨_, hP _ hC.2 _ (hQ σ hon), ha⟩
  · cases s <;> cases a <;> simp only [tDiamondRule, reduceCtorEq] at hr
    split at hr <;> cases hr

-- --------------------------------------------------------------------
-- Proposition 6.11: D□, D◇ (serial)
-- --------------------------------------------------------------------

theorem dBoxRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → SerialP fr) :
    SoundIn (frameClass P) dBoxRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [dBoxRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      exact single_same h hmem hon hb fun m f hC hQ _ hp => by
        obtain ⟨v, hv⟩ := hP _ hC.2 _ (hQ σ hon)
        exact ⟨v, hv, hp v hv⟩
  · cases s <;> cases a <;> simp only [dBoxRule, reduceCtorEq] at hr
    split at hr <;> cases hr

theorem dDiamondRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → SerialP fr) :
    SoundIn (frameClass P) dDiamondRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [dDiamondRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      exact single_same h hmem hon hb fun m f hC hQ _ hp hbox => by
        obtain ⟨v, hv⟩ := hP _ hC.2 _ (hQ σ hon)
        exact hp ⟨v, hv, hbox v hv⟩
  · cases s <;> cases a <;> simp only [dDiamondRule, reduceCtorEq] at hr
    split at hr <;> cases hr

-- --------------------------------------------------------------------
-- Proposition 6.12: B□, B◇ (symmetric)
-- --------------------------------------------------------------------

theorem bBoxRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → SymmetricP fr) :
    SoundIn (frameClass P) bBoxRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σn, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [bBoxRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · rename_i σ hpar
      change (if σn.length < 2 then none else some ⟨σn.path.dropLast⟩) = some σ at hpar
      obtain ⟨hc, rfl, hl⟩ := parentOf_spec hpar
      have hσ := parent_onBranch h hon hl
      split at hr
      · cases hr
      · cases hr
        simp only [Formula.isBasic] at hb
        exact single_same h hmem hσ hb fun m f hC hQ hi hp =>
          hp _ (hP _ hC.2 _ (hQ _ hσ) _ (hi _ _ hσ hon hc))
  · cases s <;> cases a <;> simp only [bBoxRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · split at hr <;> cases hr

theorem bDiamondRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → SymmetricP fr) :
    SoundIn (frameClass P) bDiamondRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σn, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [bDiamondRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · rename_i σ hpar
      change (if σn.length < 2 then none else some ⟨σn.path.dropLast⟩) = some σ at hpar
      obtain ⟨hc, rfl, hl⟩ := parentOf_spec hpar
      have hσ := parent_onBranch h hon hl
      split at hr
      · cases hr
      · cases hr
        simp only [Formula.isBasic] at hb
        exact single_same h hmem hσ hb fun m f hC hQ hi hp ha =>
          hp ⟨_, hP _ hC.2 _ (hQ _ hσ) _ (hi _ _ hσ hon hc), ha⟩
  · cases s <;> cases a <;> simp only [bDiamondRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · split at hr <;> cases hr

-- --------------------------------------------------------------------
-- Proposition 6.13: 4□, 4◇ (transitive)
-- --------------------------------------------------------------------

theorem fourBoxRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → TransitiveP fr) :
    SoundIn (frameClass P) fourBoxRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [fourBoxRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      refine stack_same h hmem (fun x hx => ?_) (fun m f hC hQ hi hp x hx => ?_)
      · simp only [List.mem_filterMap] at hx
        obtain ⟨τ, hτ, hx⟩ := hx
        split at hx <;> cases hx
        exact ⟨(onBranch_of_child h hτ).1, hb⟩
      · simp only [List.mem_filterMap] at hx
        obtain ⟨τ, hτ, hx⟩ := hx
        split at hx <;> cases hx
        obtain ⟨hτon, hc⟩ := onBranch_of_child h hτ
        exact fun w hw => hp w (hP _ hC.2 _ (hQ σ hon) _ (hi σ τ hon hτon hc) w hw)
  · cases s <;> cases a <;> simp only [fourBoxRule, reduceCtorEq] at hr
    split at hr <;> cases hr

theorem fourDiamondRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → TransitiveP fr) :
    SoundIn (frameClass P) fourDiamondRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [fourDiamondRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      refine stack_same h hmem (fun x hx => ?_) (fun m f hC hQ hi hp x hx => ?_)
      · simp only [List.mem_filterMap] at hx
        obtain ⟨τ, hτ, hx⟩ := hx
        split at hx <;> cases hx
        exact ⟨(onBranch_of_child h hτ).1, hb⟩
      · simp only [List.mem_filterMap] at hx
        obtain ⟨τ, hτ, hx⟩ := hx
        split at hx <;> cases hx
        obtain ⟨hτon, hc⟩ := onBranch_of_child h hτ
        exact fun ⟨w, hw, ha⟩ => hp ⟨w, hP _ hC.2 _ (hQ σ hon) _ (hi σ τ hon hτon hc) w hw, ha⟩
  · cases s <;> cases a <;> simp only [fourDiamondRule, reduceCtorEq] at hr
    split at hr <;> cases hr

-- --------------------------------------------------------------------
-- Proposition 6.14: 4r□, 4r◇ (euclidean)
-- --------------------------------------------------------------------

theorem fourRBoxRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → EuclideanP fr) :
    SoundIn (frameClass P) fourRBoxRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σn, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [fourRBoxRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · rename_i σ hpar
      change (if σn.length < 2 then none else some ⟨σn.path.dropLast⟩) = some σ at hpar
      obtain ⟨hc, rfl, hl⟩ := parentOf_spec hpar
      have hσ := parent_onBranch h hon hl
      split at hr
      · cases hr
      · cases hr
        exact single_same h hmem hσ hb fun m f hC hQ hi hp w hw =>
          hp w (hP _ hC.2 _ (hQ _ hσ) _ (hi _ _ hσ hon hc) w hw)
  · cases s <;> cases a <;> simp only [fourRBoxRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · split at hr <;> cases hr

theorem fourRDiamondRule_sound {P : Frame → Prop} (hP : ∀ fr, P fr → EuclideanP fr) :
    SoundIn (frameClass P) fourRDiamondRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σn, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [fourRDiamondRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · rename_i σ hpar
      change (if σn.length < 2 then none else some ⟨σn.path.dropLast⟩) = some σ at hpar
      obtain ⟨hc, rfl, hl⟩ := parentOf_spec hpar
      have hσ := parent_onBranch h hon hl
      split at hr
      · cases hr
      · cases hr
        exact single_same h hmem hσ hb fun m f hC hQ hi hp ⟨w, hw, ha⟩ =>
          hp ⟨w, hP _ hC.2 _ (hQ _ hσ) _ (hi _ _ hσ hon hc) w hw, ha⟩
  · cases s <;> cases a <;> simp only [fourRDiamondRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · split at hr <;> cases hr

end GamenProofs
