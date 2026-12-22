import GamenProofs.Tableau.Soundness
import GamenProofs.Correspondence

/-!
# GamenProofs.Tableau.Systems

Soundness of the extra modal rules of B&D Table 6.3 for the frame classes
of Propositions 6.10–6.14, and of the provers built from them (Table 6.4, Corollary 6.15):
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

-- --------------------------------------------------------------------
-- Table 6.4: the systems
-- --------------------------------------------------------------------

/-! ### KT (reflexive) -/

theorem systemKT_rules : ∀ r ∈ systemKT.usedPrefixRules, SoundIn (frameClass ReflexiveP) r := by
  intro r hr
  simp only [systemKT, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact tBoxRule_sound (fun _ h => h)
  · exact tDiamondRule_sound (fun _ h => h)

theorem systemKT_witness : ∀ r ∈ systemKT.witnessRules, SoundIn (frameClass ReflexiveP) r := by
  intro r hr; simp [systemKT] at hr

/-- B&D Corollary 6.15 (Table 6.4), KT (reflexive): if the tableau for `ps ⊢ c` closes, `c` holds
at every world of every well-formed model with this frame property where
all of `ps` hold. -/
theorem tableauProves_KT_sound {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemKT n ps c = .definitely true) :
    ∀ m, WellFormed m → ReflexiveP m.frame → ∀ w ∈ m.frame.worlds,
      (∀ p ∈ ps, Holds m w p) → Holds m w c :=
  fun m hwf hP w hw =>
    tableauProves_soundIn systemKT_rules systemKT_witness hps hc h m w ⟨hwf, hP⟩ hw

theorem tableauConsistent_KT_sound {fs : List Formula} {n : Nat}
    (hb : ∀ p ∈ fs, p.isBasic = true) (h : tableauConsistent systemKT n fs = .definitely false) :
    ¬ ∃ (m : Model) (w : World), WellFormed m ∧ ReflexiveP m.frame ∧ w ∈ m.frame.worlds ∧
      ∀ p ∈ fs, Holds m w p :=
  fun ⟨m, w, hm⟩ =>
    tableauConsistent_soundIn systemKT_rules systemKT_witness hb h ⟨m, w, ⟨hm.1, hm.2.1⟩, hm.2.2.1, hm.2.2.2⟩

theorem tableauProves_KT_entails {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemKT n ps c = .definitely true) {m : Model} (hwf : WellFormed m)
    (hP : ReflexiveP m.frame) : entails m ps c = .ok true :=
  entails_of_holds hwf hps hc fun w hw => tableauProves_KT_sound hps hc h m hwf hP w hw

/-! ### KD (serial) -/

theorem systemKD_rules : ∀ r ∈ systemKD.usedPrefixRules, SoundIn (frameClass SerialP) r := by
  intro r hr; simp [systemKD] at hr

theorem systemKD_witness : ∀ r ∈ systemKD.witnessRules, SoundIn (frameClass SerialP) r := by
  intro r hr
  simp only [systemKD, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact dBoxRule_sound (fun _ h => h)
  · exact dDiamondRule_sound (fun _ h => h)

/-- B&D Corollary 6.15 (Table 6.4), KD (serial): if the tableau for `ps ⊢ c` closes, `c` holds
at every world of every well-formed model with this frame property where
all of `ps` hold. -/
theorem tableauProves_KD_sound {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemKD n ps c = .definitely true) :
    ∀ m, WellFormed m → SerialP m.frame → ∀ w ∈ m.frame.worlds,
      (∀ p ∈ ps, Holds m w p) → Holds m w c :=
  fun m hwf hP w hw =>
    tableauProves_soundIn systemKD_rules systemKD_witness hps hc h m w ⟨hwf, hP⟩ hw

theorem tableauConsistent_KD_sound {fs : List Formula} {n : Nat}
    (hb : ∀ p ∈ fs, p.isBasic = true) (h : tableauConsistent systemKD n fs = .definitely false) :
    ¬ ∃ (m : Model) (w : World), WellFormed m ∧ SerialP m.frame ∧ w ∈ m.frame.worlds ∧
      ∀ p ∈ fs, Holds m w p :=
  fun ⟨m, w, hm⟩ =>
    tableauConsistent_soundIn systemKD_rules systemKD_witness hb h ⟨m, w, ⟨hm.1, hm.2.1⟩, hm.2.2.1, hm.2.2.2⟩

theorem tableauProves_KD_entails {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemKD n ps c = .definitely true) {m : Model} (hwf : WellFormed m)
    (hP : SerialP m.frame) : entails m ps c = .ok true :=
  entails_of_holds hwf hps hc fun w hw => tableauProves_KD_sound hps hc h m hwf hP w hw

/-! ### K4 (transitive) -/

theorem systemK4_rules : ∀ r ∈ systemK4.usedPrefixRules, SoundIn (frameClass TransitiveP) r := by
  intro r hr
  simp only [systemK4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact fourBoxRule_sound (fun _ h => h)
  · exact fourDiamondRule_sound (fun _ h => h)

theorem systemK4_witness : ∀ r ∈ systemK4.witnessRules, SoundIn (frameClass TransitiveP) r := by
  intro r hr; simp [systemK4] at hr

/-- B&D Corollary 6.15 (Table 6.4), K4 (transitive): if the tableau for `ps ⊢ c` closes, `c` holds
at every world of every well-formed model with this frame property where
all of `ps` hold. -/
theorem tableauProves_K4_sound {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemK4 n ps c = .definitely true) :
    ∀ m, WellFormed m → TransitiveP m.frame → ∀ w ∈ m.frame.worlds,
      (∀ p ∈ ps, Holds m w p) → Holds m w c :=
  fun m hwf hP w hw =>
    tableauProves_soundIn systemK4_rules systemK4_witness hps hc h m w ⟨hwf, hP⟩ hw

theorem tableauConsistent_K4_sound {fs : List Formula} {n : Nat}
    (hb : ∀ p ∈ fs, p.isBasic = true) (h : tableauConsistent systemK4 n fs = .definitely false) :
    ¬ ∃ (m : Model) (w : World), WellFormed m ∧ TransitiveP m.frame ∧ w ∈ m.frame.worlds ∧
      ∀ p ∈ fs, Holds m w p :=
  fun ⟨m, w, hm⟩ =>
    tableauConsistent_soundIn systemK4_rules systemK4_witness hb h ⟨m, w, ⟨hm.1, hm.2.1⟩, hm.2.2.1, hm.2.2.2⟩

theorem tableauProves_K4_entails {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemK4 n ps c = .definitely true) {m : Model} (hwf : WellFormed m)
    (hP : TransitiveP m.frame) : entails m ps c = .ok true :=
  entails_of_holds hwf hps hc fun w hw => tableauProves_K4_sound hps hc h m hwf hP w hw

/-! ### KTB (reflexive, symmetric; Lean name `systemKB`) -/

theorem systemKB_rules : ∀ r ∈ systemKB.usedPrefixRules, SoundIn (frameClass (fun fr => ReflexiveP fr ∧ SymmetricP fr)) r := by
  intro r hr
  simp only [systemKB, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact tBoxRule_sound (fun _ h => h.1)
  · exact tDiamondRule_sound (fun _ h => h.1)
  · exact bBoxRule_sound (fun _ h => h.2)
  · exact bDiamondRule_sound (fun _ h => h.2)

theorem systemKB_witness : ∀ r ∈ systemKB.witnessRules, SoundIn (frameClass (fun fr => ReflexiveP fr ∧ SymmetricP fr)) r := by
  intro r hr; simp [systemKB] at hr

/-- B&D Corollary 6.15 (Table 6.4), KTB (reflexive, symmetric; Lean name `systemKB`): if the tableau for `ps ⊢ c` closes, `c` holds
at every world of every well-formed model with this frame property where
all of `ps` hold. -/
theorem tableauProves_KB_sound {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemKB n ps c = .definitely true) :
    ∀ m, WellFormed m → (ReflexiveP m.frame ∧ SymmetricP m.frame) →
      ∀ w ∈ m.frame.worlds,
      (∀ p ∈ ps, Holds m w p) → Holds m w c :=
  fun m hwf hP w hw =>
    tableauProves_soundIn systemKB_rules systemKB_witness hps hc h m w ⟨hwf, hP⟩ hw

theorem tableauConsistent_KB_sound {fs : List Formula} {n : Nat}
    (hb : ∀ p ∈ fs, p.isBasic = true) (h : tableauConsistent systemKB n fs = .definitely false) :
    ¬ ∃ (m : Model) (w : World), WellFormed m ∧ (ReflexiveP m.frame ∧ SymmetricP m.frame) ∧
      w ∈ m.frame.worlds ∧
      ∀ p ∈ fs, Holds m w p :=
  fun ⟨m, w, hm⟩ =>
    tableauConsistent_soundIn systemKB_rules systemKB_witness hb h ⟨m, w, ⟨hm.1, hm.2.1⟩, hm.2.2.1, hm.2.2.2⟩

theorem tableauProves_KB_entails {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemKB n ps c = .definitely true) {m : Model} (hwf : WellFormed m)
    (hP : ReflexiveP m.frame ∧ SymmetricP m.frame) : entails m ps c = .ok true :=
  entails_of_holds hwf hps hc fun w hw => tableauProves_KB_sound hps hc h m hwf hP w hw

/-! ### S4 = KT4 (reflexive, transitive) -/

theorem systemS4_rules : ∀ r ∈ systemS4.usedPrefixRules, SoundIn (frameClass (fun fr => ReflexiveP fr ∧ TransitiveP fr)) r := by
  intro r hr
  simp only [systemS4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact tBoxRule_sound (fun _ h => h.1)
  · exact tDiamondRule_sound (fun _ h => h.1)
  · exact fourBoxRule_sound (fun _ h => h.2)
  · exact fourDiamondRule_sound (fun _ h => h.2)

theorem systemS4_witness : ∀ r ∈ systemS4.witnessRules, SoundIn (frameClass (fun fr => ReflexiveP fr ∧ TransitiveP fr)) r := by
  intro r hr; simp [systemS4] at hr

/-- B&D Corollary 6.15 (Table 6.4), S4 = KT4 (reflexive, transitive): if the tableau for `ps ⊢ c` closes, `c` holds
at every world of every well-formed model with this frame property where
all of `ps` hold. -/
theorem tableauProves_S4_sound {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemS4 n ps c = .definitely true) :
    ∀ m, WellFormed m → (ReflexiveP m.frame ∧ TransitiveP m.frame) →
      ∀ w ∈ m.frame.worlds,
      (∀ p ∈ ps, Holds m w p) → Holds m w c :=
  fun m hwf hP w hw =>
    tableauProves_soundIn systemS4_rules systemS4_witness hps hc h m w ⟨hwf, hP⟩ hw

theorem tableauConsistent_S4_sound {fs : List Formula} {n : Nat}
    (hb : ∀ p ∈ fs, p.isBasic = true) (h : tableauConsistent systemS4 n fs = .definitely false) :
    ¬ ∃ (m : Model) (w : World), WellFormed m ∧ (ReflexiveP m.frame ∧ TransitiveP m.frame) ∧
      w ∈ m.frame.worlds ∧
      ∀ p ∈ fs, Holds m w p :=
  fun ⟨m, w, hm⟩ =>
    tableauConsistent_soundIn systemS4_rules systemS4_witness hb h ⟨m, w, ⟨hm.1, hm.2.1⟩, hm.2.2.1, hm.2.2.2⟩

theorem tableauProves_S4_entails {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemS4 n ps c = .definitely true) {m : Model} (hwf : WellFormed m)
    (hP : ReflexiveP m.frame ∧ TransitiveP m.frame) : entails m ps c = .ok true :=
  entails_of_holds hwf hps hc fun w hw => tableauProves_S4_sound hps hc h m hwf hP w hw

/-! ### S5 = KT4B (reflexive, transitive, euclidean) -/

theorem systemS5_rules : ∀ r ∈ systemS5.usedPrefixRules, SoundIn (frameClass (fun fr => ReflexiveP fr ∧ TransitiveP fr ∧ EuclideanP fr)) r := by
  intro r hr
  simp only [systemS5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tBoxRule_sound (fun _ h => h.1)
  · exact tDiamondRule_sound (fun _ h => h.1)
  · exact bBoxRule_sound (fun _ h => symmetric_of_refl_eucl h.1 h.2.2)
  · exact bDiamondRule_sound (fun _ h => symmetric_of_refl_eucl h.1 h.2.2)
  · exact fourBoxRule_sound (fun _ h => h.2.1)
  · exact fourDiamondRule_sound (fun _ h => h.2.1)
  · exact fourRBoxRule_sound (fun _ h => h.2.2)
  · exact fourRDiamondRule_sound (fun _ h => h.2.2)

theorem systemS5_witness : ∀ r ∈ systemS5.witnessRules, SoundIn (frameClass (fun fr => ReflexiveP fr ∧ TransitiveP fr ∧ EuclideanP fr)) r := by
  intro r hr; simp [systemS5] at hr

/-- B&D Corollary 6.15 (Table 6.4), S5 = KT4B (reflexive, transitive, euclidean): if the tableau for `ps ⊢ c` closes, `c` holds
at every world of every well-formed model with this frame property where
all of `ps` hold. -/
theorem tableauProves_S5_sound {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemS5 n ps c = .definitely true) :
    ∀ m, WellFormed m → (ReflexiveP m.frame ∧ TransitiveP m.frame ∧ EuclideanP m.frame) →
      ∀ w ∈ m.frame.worlds,
      (∀ p ∈ ps, Holds m w p) → Holds m w c :=
  fun m hwf hP w hw =>
    tableauProves_soundIn systemS5_rules systemS5_witness hps hc h m w ⟨hwf, hP⟩ hw

theorem tableauConsistent_S5_sound {fs : List Formula} {n : Nat}
    (hb : ∀ p ∈ fs, p.isBasic = true) (h : tableauConsistent systemS5 n fs = .definitely false) :
    ¬ ∃ (m : Model) (w : World), WellFormed m ∧ (ReflexiveP m.frame ∧ TransitiveP m.frame ∧ EuclideanP m.frame) ∧
      w ∈ m.frame.worlds ∧
      ∀ p ∈ fs, Holds m w p :=
  fun ⟨m, w, hm⟩ =>
    tableauConsistent_soundIn systemS5_rules systemS5_witness hb h ⟨m, w, ⟨hm.1, hm.2.1⟩, hm.2.2.1, hm.2.2.2⟩

theorem tableauProves_S5_entails {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemS5 n ps c = .definitely true) {m : Model} (hwf : WellFormed m)
    (hP : ReflexiveP m.frame ∧ TransitiveP m.frame ∧ EuclideanP m.frame) : entails m ps c = .ok true :=
  entails_of_holds hwf hps hc fun w hw => tableauProves_S5_sound hps hc h m hwf hP w hw

end GamenProofs
