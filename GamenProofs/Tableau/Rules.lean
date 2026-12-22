import GamenProofs.Tableau.Branch

/-!
# GamenProofs.Tableau.Rules

Each tableau rule of system K keeps a satisfiable branch satisfiable (the
inductive step of B&D Theorem 6.6), and keeps the branch invariants.
Rules: Table 6.1 (propositional) and Table 6.2 (□T, □F, ◇T, ◇F). The
temporal rules in the same lists never fire on basic formulas.
-/

namespace GamenProofs

open Gamen

variable {S : SemClass}

/-- A rule is sound for the class `S` (B&D §6.6) if, applied to a formula
of a branch with the invariants, its additions keep the invariants, a
stack keeps the branch satisfiable in `S`, and a split keeps at least one
side satisfiable in `S`. -/
def SoundIn (S : SemClass) (r : Rule) : Prop :=
  ∀ b pf, Inv b → pf ∈ b.formulas.toList →
    (∀ adds, r pf b = .stack adds →
      Inv (b.addUnique adds) ∧ (SatIn S b → SatIn S (b.addUnique adds))) ∧
    (∀ l r', r pf b = .split l r' →
      Inv (b.addUnique l) ∧ Inv (b.addUnique r') ∧
      (SatIn S b → SatIn S (b.addUnique l) ∨ SatIn S (b.addUnique r')))

theorem onBranch_of_mem {b : Branch} {pf : PrefixedFormula} (h : pf ∈ b.formulas.toList) :
    OnBranch b pf.pfx := ⟨pf, h, rfl⟩

/-- Additions at prefixes already on the branch, that follow from `pf` in
every model of the class under every interpretation using `Q`-worlds. -/
theorem stack_same {b : Branch} {pf : PrefixedFormula} {adds : List PrefixedFormula}
    (h : Inv b) (hmem : pf ∈ b.formulas.toList)
    (hadds : ∀ x ∈ adds, OnBranch b x.pfx ∧ x.formula.isBasic = true)
    (hsat : ∀ m f, S.C m → (∀ σ, OnBranch b σ → S.Q m (f σ)) → Interp m (OnBranch b) f →
      SatPF m f pf → ∀ x ∈ adds, SatPF m f x) :
    Inv (b.addUnique adds) ∧ (SatIn S b → SatIn S (b.addUnique adds)) := by
  refine ⟨(addUnique_spec h fun x hx => ⟨(hadds x hx).2, h.2.1 _ (hadds x hx).1⟩).1, ?_⟩
  rintro ⟨m, f, hC, hQ, hs⟩
  exact ⟨m, f, hC, fun σ hσ => hQ σ (onBranch_addUnique_same h hadds hσ),
    (satWith_addUnique_same h hs fun x hx =>
      ⟨(hadds x hx).1, (hadds x hx).2, hsat m f hC hQ hs.1 (hs.2 pf hmem) x hx⟩).2⟩

theorem split_same {b : Branch} {pf : PrefixedFormula} {l r : List PrefixedFormula}
    (h : Inv b) (hmem : pf ∈ b.formulas.toList)
    (hl : ∀ x ∈ l, OnBranch b x.pfx ∧ x.formula.isBasic = true)
    (hr : ∀ x ∈ r, OnBranch b x.pfx ∧ x.formula.isBasic = true)
    (hsat : ∀ m f, SatPF m f pf → (∀ x ∈ l, SatPF m f x) ∨ (∀ x ∈ r, SatPF m f x)) :
    Inv (b.addUnique l) ∧ Inv (b.addUnique r) ∧
      (SatIn S b → SatIn S (b.addUnique l) ∨ SatIn S (b.addUnique r)) := by
  refine ⟨(addUnique_spec h fun x hx => ⟨(hl x hx).2, h.2.1 _ (hl x hx).1⟩).1,
    (addUnique_spec h fun x hx => ⟨(hr x hx).2, h.2.1 _ (hr x hx).1⟩).1, ?_⟩
  rintro ⟨m, f, hC, hQ, hs⟩
  rcases hsat m f (hs.2 pf hmem) with hL | hR
  · exact .inl ⟨m, f, hC, fun σ hσ => hQ σ (onBranch_addUnique_same h hl hσ),
      (satWith_addUnique_same h hs fun x hx => ⟨(hl x hx).1, (hl x hx).2, hL x hx⟩).2⟩
  · exact .inr ⟨m, f, hC, fun σ hσ => hQ σ (onBranch_addUnique_same h hr hσ),
      (satWith_addUnique_same h hs fun x hx => ⟨(hr x hx).1, (hr x hx).2, hR x hx⟩).2⟩

-- --------------------------------------------------------------------
-- Table 6.1: propositional rules
-- --------------------------------------------------------------------

theorem propositionalRule_sound : SoundIn S propositionalRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  constructor
  · intro adds hr
    cases s <;> cases a <;> simp only [propositionalRule, reduceCtorEq] at hr <;>
      (cases hr; simp only [Formula.isBasic, Bool.and_eq_true] at hb) <;>
      exact stack_same h hmem (by simp_all [pfTrue, pfFalse])
        (fun m f _ _ _ hp => by
          simp only [SatPF, Holds, pfTrue, pfFalse, List.mem_cons, List.mem_nil_iff, or_false,
            forall_eq_or_imp, forall_eq] at hp ⊢
          first | exact hp | exact ⟨hp.1, hp.2⟩ | simp_all)
  · intro l r hr
    cases s <;> cases a <;> simp only [propositionalRule, reduceCtorEq] at hr <;>
      (obtain ⟨rfl, rfl⟩ := hr; simp only [Formula.isBasic, Bool.and_eq_true] at hb) <;>
      exact split_same h hmem (by simp_all [pfTrue, pfFalse]) (by simp_all [pfTrue, pfFalse])
        (fun m f hp => by
          simp only [SatPF, Holds, pfTrue, pfFalse, List.mem_cons, List.mem_nil_iff, or_false,
            forall_eq_or_imp, forall_eq] at hp ⊢
          rename_i l r
          by_cases h1 : Holds m (f σ) l <;> by_cases h2 : Holds m (f σ) r <;> simp_all)

-- --------------------------------------------------------------------
-- Table 6.2: □T and ◇F (used prefixes)
-- --------------------------------------------------------------------

theorem onBranch_of_child {b : Branch} (h : Inv b) {σ τ : Prefix} (hτ : τ ∈ b.childrenOf σ) :
    OnBranch b τ ∧ τ.isChildOf σ = true := by
  rw [mem_childrenOf] at hτ
  exact ⟨(h.1.2 τ).mp hτ.1, hτ.2⟩

theorem boxTrueRule_sound : SoundIn S boxTrueRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [boxTrueRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      simp only [Formula.isBasic] at hb
      refine stack_same h hmem (fun x hx => ?_) (fun m f _ _ hi hp x hx => ?_)
      · simp only [List.mem_filterMap] at hx
        obtain ⟨τ, hτ, hx⟩ := hx
        split at hx <;> cases hx
        exact ⟨(onBranch_of_child h hτ).1, hb⟩
      · simp only [List.mem_filterMap] at hx
        obtain ⟨τ, hτ, hx⟩ := hx
        split at hx <;> cases hx
        obtain ⟨hτon, hc⟩ := onBranch_of_child h hτ
        exact hp _ (hi σ τ hon hτon hc)
  · cases s <;> cases a <;> simp only [boxTrueRule, reduceCtorEq] at hr
    split at hr <;> cases hr

theorem diamondFalseRule_sound : SoundIn S diamondFalseRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  have hon := onBranch_of_mem hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [diamondFalseRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      simp only [Formula.isBasic] at hb
      refine stack_same h hmem (fun x hx => ?_) (fun m f _ _ hi hp x hx => ?_)
      · simp only [List.mem_filterMap] at hx
        obtain ⟨τ, hτ, hx⟩ := hx
        split at hx <;> cases hx
        exact ⟨(onBranch_of_child h hτ).1, hb⟩
      · simp only [List.mem_filterMap] at hx
        obtain ⟨τ, hτ, hx⟩ := hx
        split at hx <;> cases hx
        obtain ⟨hτon, hc⟩ := onBranch_of_child h hτ
        exact fun hτa => hp ⟨_, hi σ τ hon hτon hc, hτa⟩
  · cases s <;> cases a <;> simp only [diamondFalseRule, reduceCtorEq] at hr
    split at hr <;> cases hr

-- --------------------------------------------------------------------
-- Table 6.2: □F and ◇T (a fresh prefix)
-- --------------------------------------------------------------------

theorem prefix_ext {σ τ : Prefix} (h : σ.path = τ.path) : σ = τ := by
  cases σ; cases τ; simp_all

/-- Extending an interpretation to a fresh child ν of σ, sent to a
successor `v` of σ's world, is again an interpretation. Uses
`PrefixClosed`: no child of ν is already interpreted. -/
theorem interp_extend {m : Model} {P : Prefix → Prop} {f : Prefix → World} {σ ν : Prefix}
    {v : World} (hi : Interp m P f) (hσ : P σ) (hν : ¬ P ν) (hc : ν.isChildOf σ = true)
    (hclosed : ∀ τ, P τ → PrefixOK P τ) (hv : v ∈ m.frame.accessible (f σ)) :
    Interp m (fun τ => P τ ∨ τ = ν) (fun τ => if τ = ν then v else f τ) := by
  rw [isChildOf_iff] at hc
  intro σ' τ' hσ' hτ' hc'
  rw [isChildOf_iff] at hc'
  by_cases e1 : σ' = ν <;> by_cases e2 : τ' = ν
  · subst e1; subst e2; omega
  · subst e1
    exfalso
    have hτP : P τ' := hτ'.resolve_right e2
    have hok := (hclosed τ' hτP).2 (by omega)
    rw [hc'.2] at hok
    exact hν hok
  · subst e2
    have hσP : P σ' := hσ'.resolve_right e1
    have : σ' = σ := prefix_ext (hc'.2.symm.trans hc.2)
    subst this
    simp only [e1, ite_true, ite_false]
    exact hv
  · simp only [e1, e2, ite_false]
    exact hi σ' τ' (hσ'.resolve_right e1) (hτ'.resolve_right e2) (isChildOf_iff.mpr hc')

theorem satPF_congr {m : Model} {f g : Prefix → World} {pf : PrefixedFormula}
    (h : f pf.pfx = g pf.pfx) : SatPF m f pf ↔ SatPF m g pf := by
  obtain ⟨σ, s, a⟩ := pf
  cases s <;> simp only [SatPF] at h ⊢ <;> rw [h]

/-- A single addition at a fresh child of `pf`'s prefix, whose sign and
formula hold at some successor of `pf`'s world. -/
theorem stack_fresh {b : Branch} {pf : PrefixedFormula} {s : Sign} {a : Formula}
    (h : Inv b) (hmem : pf ∈ b.formulas.toList) (hba : a.isBasic = true)
    (hsat : ∀ m f, S.C m → S.Q m (f pf.pfx) → SatPF m f pf →
      ∃ v ∈ m.frame.accessible (f pf.pfx), SatPF m (fun _ => v) ⟨b.freshPrefix pf.pfx, s, a⟩) :
    Inv (b.addUnique [⟨b.freshPrefix pf.pfx, s, a⟩]) ∧
      (SatIn S b → SatIn S (b.addUnique [⟨b.freshPrefix pf.pfx, s, a⟩])) := by
  have hon := onBranch_of_mem hmem
  have spec := addUnique_spec (adds := [⟨b.freshPrefix pf.pfx, s, a⟩]) h fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨hba, fresh_prefixOK hon⟩
  refine ⟨spec.1, ?_⟩
  rintro ⟨m, f, hC, hQ, hi, hs⟩
  obtain ⟨v, hv, hpv⟩ := hsat m f hC (hQ _ hon) (hs pf hmem)
  let ν := b.freshPrefix pf.pfx
  have hνnot := fresh_not_onBranch h pf.pfx
  refine ⟨m, fun τ => if τ = ν then v else f τ, hC, ?_, ?_, ?_⟩
  · rintro σ ⟨x, hx, rfl⟩
    rcases (spec.2 x).mp hx with hx | hx
    · have hne : x.pfx ≠ ν := fun e => hνnot (by
        have e' : x.pfx = b.freshPrefix pf.pfx := e
        rw [← e']; exact onBranch_of_mem hx)
      simp only [hne, ite_false]; exact hQ _ (onBranch_of_mem hx)
    · simp only [List.mem_singleton] at hx; subst hx
      simp only [ν, ite_true]; exact S.closed m hC _ v (hQ _ hon) hv
  · refine interp_congr ?_ (interp_extend hi hon hνnot (freshPrefix_isChildOf b pf.pfx)
      (h.2.1) hv)
    rintro σ ⟨x, hx, rfl⟩
    rcases (spec.2 x).mp hx with hx | hx
    · exact .inl ⟨x, hx, rfl⟩
    · simp only [List.mem_singleton] at hx; subst hx; exact .inr rfl
  · intro x hx
    rcases (spec.2 x).mp hx with hx | hx
    · have hne : x.pfx ≠ ν := fun e => hνnot (by
        have e' : x.pfx = b.freshPrefix pf.pfx := e
        rw [← e']; exact onBranch_of_mem hx)
      exact (satPF_congr (by simp [hne])).mpr (hs x hx)
    · simp only [List.mem_singleton] at hx; subst hx
      exact (satPF_congr (by simp [ν])).mpr hpv

theorem boxFalseRule_sound : SoundIn S boxFalseRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [boxFalseRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      simp only [Formula.isBasic] at hb
      refine stack_fresh (pf := ⟨σ, _, _⟩) (s := _) (a := _) h hmem hb fun m f _ _ hp => ?_
      simp only [SatPF, Holds, Classical.not_forall] at hp ⊢
      obtain ⟨v, hva, hn⟩ := hp
      exact ⟨v, hva, hn⟩
  · cases s <;> cases a <;> simp only [boxFalseRule, reduceCtorEq] at hr
    split at hr <;> cases hr

theorem diamondTrueRule_sound : SoundIn S diamondTrueRule := by
  intro b pf h hmem
  have hb := h.2.2 pf hmem
  obtain ⟨σ, s, a⟩ := pf
  refine ⟨fun adds hr => ?_, fun l r hr => ?_⟩
  · cases s <;> cases a <;> simp only [diamondTrueRule, reduceCtorEq] at hr
    split at hr
    · cases hr
    · cases hr
      simp only [Formula.isBasic] at hb
      refine stack_fresh (pf := ⟨σ, _, _⟩) (s := _) (a := _) h hmem hb fun m f _ _ hp => ?_
      simp only [SatPF, Holds] at hp ⊢
      exact hp
  · cases s <;> cases a <;> simp only [diamondTrueRule, reduceCtorEq] at hr
    split at hr <;> cases hr

-- --------------------------------------------------------------------
-- Temporal rules never fire on basic formulas
-- --------------------------------------------------------------------

theorem sound_of_noRule {r : Rule}
    (h : ∀ b pf, Inv b → pf ∈ b.formulas.toList → r pf b = .noRule) : SoundIn S r :=
  fun b pf hi hm => ⟨fun _ hr => (by rw [h b pf hi hm] at hr; cases hr),
    fun _ _ hr => (by rw [h b pf hi hm] at hr; cases hr)⟩

theorem futureRules_noRule {b : Branch} {pf : PrefixedFormula} (hb : pf.formula.isBasic = true) :
    futureBoxTrueRule pf b = .noRule ∧ futureBoxFalseRule pf b = .noRule ∧
      futureDiamondTrueRule pf b = .noRule ∧ futureDiamondFalseRule pf b = .noRule := by
  obtain ⟨σ, s, a⟩ := pf
  cases s <;> cases a <;> simp_all [Formula.isBasic, futureBoxTrueRule, futureBoxFalseRule,
    futureDiamondTrueRule, futureDiamondFalseRule]

theorem futureBoxTrueRule_sound : SoundIn S futureBoxTrueRule :=
  sound_of_noRule fun _ pf hi hm => (futureRules_noRule (hi.2.2 pf hm)).1
theorem futureBoxFalseRule_sound : SoundIn S futureBoxFalseRule :=
  sound_of_noRule fun _ pf hi hm => (futureRules_noRule (hi.2.2 pf hm)).2.1
theorem futureDiamondTrueRule_sound : SoundIn S futureDiamondTrueRule :=
  sound_of_noRule fun _ pf hi hm => (futureRules_noRule (hi.2.2 pf hm)).2.2.1
theorem futureDiamondFalseRule_sound : SoundIn S futureDiamondFalseRule :=
  sound_of_noRule fun _ pf hi hm => (futureRules_noRule (hi.2.2 pf hm)).2.2.2

-- --------------------------------------------------------------------
-- Rule lists
-- --------------------------------------------------------------------

theorem tryRules_sound : ∀ {rs : List Rule}, (∀ r ∈ rs, SoundIn S r) → SoundIn S (tryRules rs)
  | [], _ => sound_of_noRule fun _ _ _ _ => rfl
  | r :: rs, hs => by
    intro b pf hi hm
    have hr := hs r (by simp) b pf hi hm
    have hrest := tryRules_sound (rs := rs) (fun r' h' => hs r' (by simp [h'])) b pf hi hm
    cases hrpf : r pf b with
    | noRule =>
      have e : tryRules (r :: rs) pf b = tryRules rs pf b := by simp only [tryRules, hrpf]
      rw [e]; exact hrest
    | stack adds =>
      have e : tryRules (r :: rs) pf b = r pf b := by simp only [tryRules, hrpf]
      rw [e]; exact hr
    | split l r' =>
      have e : tryRules (r :: rs) pf b = r pf b := by simp only [tryRules, hrpf]
      rw [e]; exact hr

/-- The priority-1 rules of a system: propositional, □T, ◇F, the two
temporal used-prefix rules (which never fire on basic formulas), then the
system's own used-prefix rules. -/
theorem tryPriority1_sound {sys : System} (hsys : ∀ r ∈ sys.usedPrefixRules, SoundIn S r) :
    SoundIn S (tryPriority1 sys) := by
  unfold tryPriority1
  apply tryRules_sound
  intro r hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl) | hr
  · exact propositionalRule_sound
  · exact boxTrueRule_sound
  · exact diamondFalseRule_sound
  · exact futureBoxTrueRule_sound
  · exact futureDiamondFalseRule_sound
  · exact hsys r hr

theorem tryPriority1_K_sound : SoundIn S (tryPriority1 systemK) :=
  tryPriority1_sound fun r hr => by simp [systemK] at hr

end GamenProofs
