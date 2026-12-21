import GamenProofs.Spec

/-!
# GamenProofs.Bridge

The executable model checker `Gamen.satisfies` implements B&D
Definition 1.7: on a well-formed model, at a world of the model, for a
formula of the basic modal language, `satisfies` never errors and returns
`true` exactly when `Holds` (the proof-only specification in
`GamenProofs.Spec`) says the formula is true there.
-/

namespace GamenProofs

open Gamen

/-- `List.allM` in `Except String` computes `∀` when each step does. -/
theorem allM_correct {α : Type} {p : α → Except String Bool} {P : α → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ b, p x = .ok b ∧ (b = true ↔ P x)) →
      ∃ b, l.allM p = .ok b ∧ (b = true ↔ ∀ x ∈ l, P x)
  | [], _ => ⟨true, rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨b, hb, hP⟩ := h x (by simp)
    obtain ⟨bs, hbs, hPs⟩ := allM_correct (l := xs) fun y hy => h y (by simp [hy])
    cases b with
    | false =>
      refine ⟨false, ?_, ?_⟩
      · simp [hb]; rfl
      · simp only [Bool.false_eq_true, false_iff, List.mem_cons, forall_eq_or_imp, not_and]
        exact fun hx => absurd (hP.mpr hx) (by simp)
    | true =>
      refine ⟨bs, ?_, ?_⟩
      · simp [hb, hbs]; rfl
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun h' => ⟨hP.mp rfl, hPs.mp h'⟩, fun h' => hPs.mpr h'.2⟩

/-- `List.anyM` in `Except String` computes `∃` when each step does. -/
theorem anyM_correct {α : Type} {p : α → Except String Bool} {P : α → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ b, p x = .ok b ∧ (b = true ↔ P x)) →
      ∃ b, l.anyM p = .ok b ∧ (b = true ↔ ∃ x ∈ l, P x)
  | [], _ => ⟨false, rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨b, hb, hP⟩ := h x (by simp)
    obtain ⟨bs, hbs, hPs⟩ := anyM_correct (l := xs) fun y hy => h y (by simp [hy])
    cases b with
    | true =>
      refine ⟨true, ?_, ?_⟩
      · simp [hb]; rfl
      · simp only [List.mem_cons, exists_eq_or_imp, true_iff]
        exact .inl (hP.mp rfl)
    | false =>
      refine ⟨bs, ?_, ?_⟩
      · simp [hb, hbs]; rfl
      · simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · exact fun h' => .inr (hPs.mp h')
        · rintro (h' | h')
          · exact absurd (hP.mpr h') (by simp)
          · exact hPs.mpr h'

/-- **B&D Definition 1.7 is implemented.** On a well-formed model, at a
world of the model, `satisfies` returns a value for every basic formula,
and that value is `true` exactly when the formula holds. -/
theorem satisfies_correct {m : Model} (hwf : WellFormed m) :
    ∀ {f : Formula} {w : World}, w ∈ m.frame.worlds → f.isBasic = true →
      ∃ b, satisfies m w f = .ok b ∧ (b = true ↔ Holds m w f) := by
  intro f
  induction f with
  | bot =>
    intro w hw _
    refine ⟨false, ?_, by simp [Holds]⟩
    rw [satisfies.eq_def]; simp [Std.TreeSet.mem_iff_contains.mp hw]; rfl
  | atomF a =>
    intro w hw _
    refine ⟨(m.valuation.getD a ∅).contains w, ?_, by simp [Holds, Std.TreeSet.contains_iff_mem]⟩
    rw [satisfies.eq_def]; simp [Std.TreeSet.mem_iff_contains.mp hw]; rfl
  | not g ih =>
    intro w hw hb
    obtain ⟨b, hs, hP⟩ := ih hw (by simpa [Formula.isBasic] using hb)
    refine ⟨!b, ?_, ?_⟩
    · rw [satisfies.eq_def]; simp [Std.TreeSet.mem_iff_contains.mp hw, hs]; rfl
    · simp only [Holds]; cases b <;> simp_all
  | and l r ihl ihr =>
    intro w hw hb
    simp only [Formula.isBasic, Bool.and_eq_true] at hb
    obtain ⟨bl, hl, hPl⟩ := ihl hw hb.1
    obtain ⟨br, hr, hPr⟩ := ihr hw hb.2
    refine ⟨bl && br, ?_, ?_⟩
    · rw [satisfies.eq_def]
      cases bl <;> simp [Std.TreeSet.mem_iff_contains.mp hw, hl, hr] <;> rfl
    · simp only [Holds]; cases bl <;> cases br <;> simp_all
  | or l r ihl ihr =>
    intro w hw hb
    simp only [Formula.isBasic, Bool.and_eq_true] at hb
    obtain ⟨bl, hl, hPl⟩ := ihl hw hb.1
    obtain ⟨br, hr, hPr⟩ := ihr hw hb.2
    refine ⟨bl || br, ?_, ?_⟩
    · rw [satisfies.eq_def]
      cases bl <;> simp [Std.TreeSet.mem_iff_contains.mp hw, hl, hr] <;> rfl
    · simp only [Holds]; cases bl <;> cases br <;> simp_all
  | implies l r ihl ihr =>
    intro w hw hb
    simp only [Formula.isBasic, Bool.and_eq_true] at hb
    obtain ⟨bl, hl, hPl⟩ := ihl hw hb.1
    obtain ⟨br, hr, hPr⟩ := ihr hw hb.2
    refine ⟨!bl || br, ?_, ?_⟩
    · rw [satisfies.eq_def]
      cases bl <;> simp [Std.TreeSet.mem_iff_contains.mp hw, hl, hr] <;> rfl
    · simp only [Holds]; cases bl <;> cases br <;> simp_all
  | iff l r ihl ihr =>
    intro w hw hb
    simp only [Formula.isBasic, Bool.and_eq_true] at hb
    obtain ⟨bl, hl, hPl⟩ := ihl hw hb.1
    obtain ⟨br, hr, hPr⟩ := ihr hw hb.2
    refine ⟨bl == br, ?_, ?_⟩
    · rw [satisfies.eq_def]; simp [Std.TreeSet.mem_iff_contains.mp hw, hl, hr]; rfl
    · rw [holds_iff_abbrev]; cases bl <;> cases br <;> simp_all
  | box g ih =>
    intro w hw hb
    have hb' : g.isBasic = true := by simpa [Formula.isBasic] using hb
    obtain ⟨b, hs, hP⟩ := allM_correct (p := (satisfies m · g)) (P := (Holds m · g))
      (l := (m.frame.accessible w).toList) fun v hv =>
        ih (hwf w v hw (Std.TreeSet.mem_toList.mp hv)) hb'
    refine ⟨b, ?_, ?_⟩
    · rw [satisfies.eq_def]; simp [Std.TreeSet.mem_iff_contains.mp hw]; exact hs
    · simp only [Holds]; rw [hP]; simp [Std.TreeSet.mem_toList]
  | diamond g ih =>
    intro w hw hb
    have hb' : g.isBasic = true := by simpa [Formula.isBasic] using hb
    obtain ⟨b, hs, hP⟩ := anyM_correct (p := (satisfies m · g)) (P := (Holds m · g))
      (l := (m.frame.accessible w).toList) fun v hv =>
        ih (hwf w v hw (Std.TreeSet.mem_toList.mp hv)) hb'
    refine ⟨b, ?_, ?_⟩
    · rw [satisfies.eq_def]; simp [Std.TreeSet.mem_iff_contains.mp hw]; exact hs
    · simp only [Holds]; rw [hP]; simp [Std.TreeSet.mem_toList]
  | _ => intro w _ hb; simp [Formula.isBasic] at hb

/-- `satisfies` returns `true` exactly on the worlds where `Holds` does. -/
theorem satisfies_eq_true_iff {m : Model} {w : World} {f : Formula} (hwf : WellFormed m)
    (hw : w ∈ m.frame.worlds) (hb : f.isBasic = true) :
    satisfies m w f = .ok true ↔ Holds m w f := by
  obtain ⟨b, hs, hP⟩ := satisfies_correct hwf hw hb
  rw [hs, ← hP]
  exact ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩

/-- B&D Definition 1.9: `isTrueIn` computes truth in a model. -/
theorem isTrueIn_correct {m : Model} {f : Formula} (hwf : WellFormed m)
    (hb : f.isBasic = true) :
    ∃ b, isTrueIn m f = .ok b ∧ (b = true ↔ ∀ w ∈ m.frame.worlds, Holds m w f) := by
  obtain ⟨b, hs, hP⟩ := allM_correct (p := (satisfies m · f)) (P := (Holds m · f))
    (l := m.frame.worlds.toList) fun w hw =>
      satisfies_correct hwf (Std.TreeSet.mem_toList.mp hw) hb
  exact ⟨b, hs, by rw [hP]; simp [Std.TreeSet.mem_toList]⟩

end GamenProofs
