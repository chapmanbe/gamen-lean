import GamenProofs.Tableau.Rules

/-!
# GamenProofs.Tableau.Step

One expansion step of the K prover (`applyAllRules systemK`) keeps the
invariants on every resulting branch and keeps some branch satisfiable:
the inductive step of B&D Theorem 6.6, lifted from single rules
(`GamenProofs.Tableau.Rules`) through the passes that choose which rule
to apply. The passes' bookkeeping (`scanStart`, `expanded`, the `==`
checks that skip no-op additions) only decides *which* sound step is
taken, so it plays no part in the proof.
-/

namespace GamenProofs

open Gamen

/-- What a step must deliver from branch `b`: every result keeps the
invariants, and if `b` was satisfiable, so is some result. -/
def Good (b : Branch) (bs : List Branch) : Prop :=
  (∀ b' ∈ bs, Inv b') ∧ (SatBranch b → ∃ b' ∈ bs, SatBranch b')

variable {S : SemClass}

/-- `Good`, for satisfiability in the class `S`. -/
def GoodIn (S : SemClass) (b : Branch) (bs : List Branch) : Prop :=
  (∀ b' ∈ bs, Inv b') ∧ (SatIn S b → ∃ b' ∈ bs, SatIn S b')

theorem good_of_goodIn {b : Branch} {bs : List Branch} (h : GoodIn kClass b bs) : Good b bs :=
  ⟨h.1, fun hs => let ⟨b', hb', hs'⟩ := h.2 (kClass_satIn_iff.mpr hs)
    ⟨b', hb', kClass_satIn_iff.mp hs'⟩⟩

/-- `b'` stores the same formulas as `b` (only bookkeeping fields differ). -/
def SameContent (b b' : Branch) : Prop :=
  b'.formulas = b.formulas ∧ b'.members = b.members ∧ b'.prefixes = b.prefixes

theorem onBranch_sameContent {b b' : Branch} (h : SameContent b b') {σ : Prefix} :
    OnBranch b' σ ↔ OnBranch b σ := by
  simp only [OnBranch, h.1]

theorem inv_sameContent {b b' : Branch} (h : SameContent b b') : Inv b → Inv b' := by
  rintro ⟨⟨hm, hp⟩, hc, ha⟩
  refine ⟨⟨fun pf => ?_, fun σ => ?_⟩, fun σ hσ => ?_, fun pf hpf => ?_⟩
  · rw [h.2.1, h.1]; exact hm pf
  · rw [h.2.2, onBranch_sameContent h]; exact hp σ
  · exact prefixOK_mono (fun _ => (onBranch_sameContent h).mpr)
      (hc σ ((onBranch_sameContent h).mp hσ))
  · rw [h.1] at hpf; exact ha pf hpf

theorem sat_sameContent {b b' : Branch} (h : SameContent b b') : SatIn S b → SatIn S b' := by
  rintro ⟨m, f, hC, hQ, hi, hs⟩
  refine ⟨m, f, hC, fun σ hσ => hQ σ ((onBranch_sameContent h).mp hσ),
    interp_congr (fun _ => (onBranch_sameContent h).mp) hi, fun pf hpf => ?_⟩
  rw [h.1] at hpf; exact hs pf hpf

/-- A stack result of a sound rule, with its bookkeeping fields reset. -/
theorem good_stack {b : Branch} {r : Rule} {pf : PrefixedFormula} {adds : List PrefixedFormula}
    (hr : SoundIn S r) (h : Inv b) (hm : pf ∈ b.formulas.toList) (he : r pf b = .stack adds)
    {b' : Branch} (hs : SameContent (b.addUnique adds) b') : GoodIn S b [b'] := by
  have := (hr b pf h hm).1 adds he
  refine ⟨fun x hx => ?_, fun hsat => ⟨b', by simp, sat_sameContent hs (this.2 hsat)⟩⟩
  simp only [List.mem_singleton] at hx; subst hx
  exact inv_sameContent hs this.1

theorem getElem!_mem {b : Branch} {i : Nat} (hi : i < b.formulas.size) :
    b.formulas[i]! ∈ b.formulas.toList := by
  rw [getElem!_pos b.formulas i hi]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)

/-- The loops of `tryPriority1Pass`, `tryWitnessPass` and `tryBetaPass` as
elaborated: each iteration continues with `(none, ())` or stops early
with `(some r, ())`. If every early stop satisfies `Q`, so does the
loop's early-return slot. -/
theorem forIn_early {α γ : Type} {l : List α}
    {f : α → Option γ × Unit → Id (ForInStep (Option γ × Unit))} {Q : γ → Prop}
    (hf : ∀ x ∈ l, ∀ s, f x s = .yield (none, ()) ∨ ∃ g, Q g ∧ f x s = .done (some g, ())) :
    ∀ g, (forIn l ((none : Option γ), ()) f).1 = some g → Q g := by
  induction l with
  | nil => intro g h; simp at h
  | cons x xs ih =>
    intro g h
    rw [List.forIn_cons] at h
    rcases hf x (by simp) (none, ()) with e | ⟨g', hg', e⟩
    · simp only [e] at h
      exact ih (fun y hy => hf y (by simp [hy])) g h
    · simp only [e] at h
      cases h; exact hg'

theorem tryPriority1Pass_sound {sys : System} (hsys : ∀ r ∈ sys.usedPrefixRules, SoundIn S r)
    {b : Branch} {bs : List Branch} (h : Inv b)
    (he : tryPriority1Pass sys b = some bs) : GoodIn S b bs := by
  unfold tryPriority1Pass at he
  simp only [Id.run, bind, pure] at he
  split at he
  · rename_i r hr
    cases he
    refine forIn_early (Q := fun (r : Option (List Branch)) => ∀ bs, r = some bs → GoodIn S b bs)
      ?_ _ hr bs rfl
    intro i hi s
    simp only [List.mem_range'_1] at hi
    have hmem := getElem!_mem (b := b) (i := i) (by omega)
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    split
    · rename_i adds hadds
      split
      · exact .inl rfl
      · refine .inr ⟨_, fun bs' e => ?_, rfl⟩
        cases e
        exact good_stack (tryPriority1_sound hsys) h hmem hadds ⟨rfl, rfl, rfl⟩
    · exact .inl rfl
  · cases he

theorem tryWitnessPass_K : tryWitnessPass systemK b = none := rfl

/-- `tryWitnessCreatingPass` with a sound rule. -/
theorem tryWitnessCreatingPass_sound {isCandidate : PrefixedFormula → Bool} {rule : Rule}
    (hr : SoundIn S rule) {b : Branch} {bs : List Branch} (h : Inv b)
    (he : tryWitnessCreatingPass isCandidate rule b = some bs) : GoodIn S b bs := by
  unfold tryWitnessCreatingPass at he
  simp only [bind, Option.bind] at he
  split at he
  · cases he
  · rename_i pf hpf
    have hm : pf ∈ b.formulas.toList := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hpf)
    dsimp only at he
    split at he
    · rename_i adds hadds
      split at he
      · cases he
      · cases he
        exact good_stack hr h hm hadds ⟨rfl, rfl, rfl⟩
    · cases he

theorem tryBoxFalsePass_sound {b : Branch} {bs : List Branch} (h : Inv b)
    (he : tryBoxFalsePass b = some bs) : GoodIn S b bs :=
  tryWitnessCreatingPass_sound (tryRules_sound fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact boxFalseRule_sound
    · exact futureBoxFalseRule_sound) h he

theorem tryDiamondTruePass_sound {b : Branch} {bs : List Branch} (h : Inv b)
    (he : tryDiamondTruePass b = some bs) : GoodIn S b bs :=
  tryWitnessCreatingPass_sound (tryRules_sound fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact diamondTrueRule_sound
    · exact futureDiamondTrueRule_sound) h he

theorem tryBetaPass_sound {sys : System} (hsys : ∀ r ∈ sys.usedPrefixRules, SoundIn S r)
    {b : Branch} {bs : List Branch} (h : Inv b)
    (he : tryBetaPass sys b = some bs) : GoodIn S b bs := by
  unfold tryBetaPass at he
  simp only [Id.run, bind, pure] at he
  split at he
  · rename_i r hr
    cases he
    refine forIn_early (Q := fun (r : Option (List Branch)) => ∀ bs, r = some bs → GoodIn S b bs)
      ?_ _ hr bs rfl
    intro i hi s
    simp only [List.mem_range] at hi
    have hmem := getElem!_mem (b := b) (i := i) (by omega)
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    split
    · rename_i l r hlr
      have hs := (tryPriority1_sound hsys b _ h hmem).2 l r hlr
      have hpar : SameContent b { b with expanded := b.expanded.insert i } := ⟨rfl, rfl, rfl⟩
      split
      · exact .inl rfl
      split
      · refine .inr ⟨_, fun bs' e => ?_, rfl⟩
        cases e
        refine ⟨fun x hx => ?_, fun hsat => ⟨_, List.mem_cons_self, sat_sameContent hpar hsat⟩⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact inv_sameContent hpar h
        · exact inv_sameContent ⟨rfl, rfl, rfl⟩ hs.2.1
      split
      · refine .inr ⟨_, fun bs' e => ?_, rfl⟩
        cases e
        refine ⟨fun x hx => ?_, fun hsat =>
          ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, sat_sameContent hpar hsat⟩⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact inv_sameContent ⟨rfl, rfl, rfl⟩ hs.1
        · exact inv_sameContent hpar h
      · refine .inr ⟨_, fun bs' e => ?_, rfl⟩
        cases e
        refine ⟨fun x hx => ?_, fun hsat => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact inv_sameContent ⟨rfl, rfl, rfl⟩ hs.1
          · exact inv_sameContent ⟨rfl, rfl, rfl⟩ hs.2.1
        · rcases hs.2.2 hsat with hl | hr'
          · exact ⟨_, List.mem_cons_self, sat_sameContent ⟨rfl, rfl, rfl⟩ hl⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
              sat_sameContent ⟨rfl, rfl, rfl⟩ hr'⟩
    · exact .inl rfl
  · cases he

theorem orElse_eq_some {α : Type} {a b : Option α} {x : α} (h : (a <|> b) = some x) :
    a = some x ∨ b = some x := by
  cases a with
  | none => exact .inr h
  | some y => exact .inl h

/-- The system's witness rules (D□, D◇ for KD), run over every formula. -/
theorem tryWitnessPass_sound {sys : System} (hw : ∀ r ∈ sys.witnessRules, SoundIn S r)
    {b : Branch} {bs : List Branch} (h : Inv b) (he : tryWitnessPass sys b = some bs) :
    GoodIn S b bs := by
  unfold tryWitnessPass at he
  simp only [Id.run, bind, pure] at he
  split at he
  · cases he
  split at he
  · rename_i r hr
    cases he
    rw [← Array.forIn_toList] at hr
    refine forIn_early (Q := fun (r : Option (List Branch)) => ∀ bs, r = some bs → GoodIn S b bs)
      ?_ _ hr bs rfl
    intro pf hpf s
    split
    · exact .inl rfl
    split
    · rename_i adds hadds
      split
      · exact .inl rfl
      · refine .inr ⟨_, fun bs' e => ?_, rfl⟩
        cases e
        exact good_stack (tryRules_sound hw) h hpf hadds ⟨rfl, rfl, rfl⟩
    · exact .inl rfl
  · cases he

/-- **One expansion step is sound** for a system whose own rules are sound
for the class `S`. -/
theorem applyAllRules_sound {sys : System} (hp : ∀ r ∈ sys.usedPrefixRules, SoundIn S r)
    (hw : ∀ r ∈ sys.witnessRules, SoundIn S r) {b : Branch} (h : Inv b) :
    GoodIn S b (applyAllRules sys b) := by
  have self : GoodIn S b [b] :=
    ⟨fun x hx => by simp at hx; exact hx ▸ h, fun hs => ⟨b, by simp, hs⟩⟩
  unfold applyAllRules
  split
  · exact self
  · cases hpass : (tryPriority1Pass sys b <|> tryBoxFalsePass b <|> tryDiamondTruePass b
        <|> tryWitnessPass sys b <|> tryBetaPass sys b) with
    | none => exact self
    | some bs =>
      simp only [Option.getD_some]
      rcases orElse_eq_some hpass with e | hpass
      · exact tryPriority1Pass_sound hp h e
      rcases orElse_eq_some hpass with e | hpass
      · exact tryBoxFalsePass_sound h e
      rcases orElse_eq_some hpass with e | hpass
      · exact tryDiamondTruePass_sound h e
      rcases orElse_eq_some hpass with e | hpass
      · exact tryWitnessPass_sound hw h e
      · exact tryBetaPass_sound hp h hpass

/-- **One expansion step of the K prover is sound.** -/
theorem applyAllRules_K_sound {b : Branch} (h : Inv b) : Good b (applyAllRules systemK b) :=
  good_of_goodIn (applyAllRules_sound (fun r hr => by simp [systemK] at hr)
    (fun r hr => by simp [systemK] at hr) h)

end GamenProofs
