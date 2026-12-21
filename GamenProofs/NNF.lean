import GamenProofs.Bridge

/-!
# GamenProofs.NNF

`Formula.toNNF` preserves truth on the basic modal language, and so does
not change what `satisfies` returns. Its helper `pushNeg f` is the
negation normal form of `¬f`, so it holds exactly where `f` fails. The
`□`/`◇` cases are B&D Proposition 1.8 (□A ⊩-equivalent to ¬◇¬A, and
dually).

This replaces, for basic formulas, the property test that `toNNF`
preserves truth (`Tests/Main.lean`, "Negation Normal Form"); that test
still covers the other operators.
-/

namespace GamenProofs

open Gamen

/-- Both halves of the mutual definition at once, by induction on `f`:
`toNNF f` and `pushNeg f` stay basic, `toNNF f` holds iff `f` does, and
`pushNeg f` holds iff `f` does not. -/
theorem nnf_basic_and_holds {m : Model} :
    ∀ {f : Formula}, f.isBasic = true →
      f.toNNF.isBasic = true ∧ f.pushNeg.isBasic = true ∧
      (∀ w, Holds m w f.toNNF ↔ Holds m w f) ∧
      (∀ w, Holds m w f.pushNeg ↔ ¬ Holds m w f) := by
  intro f
  induction f with
  | bot => intro _; simp [Formula.toNNF, Formula.pushNeg, Formula.isBasic, Holds]
  | atomF a => intro _; simp [Formula.toNNF, Formula.pushNeg, Formula.isBasic, Holds]
  | not g ih =>
    intro hb
    obtain ⟨b1, b2, h1, h2⟩ := ih (by simpa [Formula.isBasic] using hb)
    refine ⟨by simpa [Formula.toNNF] using b2, by simpa [Formula.pushNeg] using b1, ?_, ?_⟩
    · intro w; simp only [Formula.toNNF, Holds]; exact h2 w
    · intro w; simp only [Formula.pushNeg, Holds, Classical.not_not]; exact h1 w
  | and l r ihl ihr =>
    intro hb
    simp only [Formula.isBasic, Bool.and_eq_true] at hb
    obtain ⟨l1, l2, lh1, lh2⟩ := ihl hb.1
    obtain ⟨r1, r2, rh1, rh2⟩ := ihr hb.2
    refine ⟨by simp [Formula.toNNF, Formula.isBasic, l1, r1],
      by simp [Formula.pushNeg, Formula.isBasic, l2, r2], ?_, ?_⟩
    · intro w; simp only [Formula.toNNF, Holds, lh1, rh1]
    · intro w; simp only [Formula.pushNeg, Holds, lh2, rh2]; exact (Classical.not_and_iff_not_or_not).symm
  | or l r ihl ihr =>
    intro hb
    simp only [Formula.isBasic, Bool.and_eq_true] at hb
    obtain ⟨l1, l2, lh1, lh2⟩ := ihl hb.1
    obtain ⟨r1, r2, rh1, rh2⟩ := ihr hb.2
    refine ⟨by simp [Formula.toNNF, Formula.isBasic, l1, r1],
      by simp [Formula.pushNeg, Formula.isBasic, l2, r2], ?_, ?_⟩
    · intro w; simp only [Formula.toNNF, Holds, lh1, rh1]
    · intro w; simp only [Formula.pushNeg, Holds, lh2, rh2]; exact not_or.symm
  | implies l r ihl ihr =>
    intro hb
    simp only [Formula.isBasic, Bool.and_eq_true] at hb
    obtain ⟨l1, l2, lh1, lh2⟩ := ihl hb.1
    obtain ⟨r1, r2, rh1, rh2⟩ := ihr hb.2
    refine ⟨by simp [Formula.toNNF, Formula.isBasic, l2, r1],
      by simp [Formula.pushNeg, Formula.isBasic, l1, r2], ?_, ?_⟩
    · intro w; simp only [Formula.toNNF, Holds, lh2, rh1]
    · intro w; simp only [Formula.pushNeg, Holds, lh1, rh2, not_or, Classical.not_not]
  | iff l r ihl ihr =>
    intro hb
    simp only [Formula.isBasic, Bool.and_eq_true] at hb
    obtain ⟨l1, l2, lh1, lh2⟩ := ihl hb.1
    obtain ⟨r1, r2, rh1, rh2⟩ := ihr hb.2
    refine ⟨by simp [Formula.toNNF, Formula.isBasic, l1, l2, r1, r2],
      by simp [Formula.pushNeg, Formula.isBasic, l1, l2, r1, r2], ?_, ?_⟩
    · intro w; simp only [Formula.toNNF, Holds, lh1, lh2, rh1, rh2]
      by_cases a : Holds m w l <;> by_cases b : Holds m w r <;> simp [a, b]
    · intro w; simp only [Formula.pushNeg, Holds, lh1, lh2, rh1, rh2]
      by_cases a : Holds m w l <;> by_cases b : Holds m w r <;> simp [a, b]
  | box g ih =>
    intro hb
    obtain ⟨b1, b2, h1, h2⟩ := ih (by simpa [Formula.isBasic] using hb)
    refine ⟨by simpa [Formula.toNNF, Formula.isBasic] using b1,
      by simpa [Formula.pushNeg, Formula.isBasic] using b2, ?_, ?_⟩
    · intro w; simp only [Formula.toNNF, Holds, h1]
    · intro w; simp only [Formula.pushNeg, Holds, h2]
      constructor
      · rintro ⟨v, hv, h⟩ hall; exact h (hall v hv)
      · intro h
        apply Classical.byContradiction; intro hc
        exact h fun v hv => Classical.byContradiction fun hn => hc ⟨v, hv, hn⟩
  | diamond g ih =>
    intro hb
    obtain ⟨b1, b2, h1, h2⟩ := ih (by simpa [Formula.isBasic] using hb)
    refine ⟨by simpa [Formula.toNNF, Formula.isBasic] using b1,
      by simpa [Formula.pushNeg, Formula.isBasic] using b2, ?_, ?_⟩
    · intro w; simp only [Formula.toNNF, Holds, h1]
    · intro w; simp only [Formula.pushNeg, Holds, h2, not_exists, not_and]
  | _ => intro hb; simp [Formula.isBasic] at hb

theorem isBasic_toNNF {f : Formula} (hb : f.isBasic = true) : f.toNNF.isBasic = true :=
  (nnf_basic_and_holds (m := default) hb).1

theorem isBasic_pushNeg {f : Formula} (hb : f.isBasic = true) : f.pushNeg.isBasic = true :=
  (nnf_basic_and_holds (m := default) hb).2.1

theorem holds_toNNF {m : Model} {w : World} {f : Formula} (hb : f.isBasic = true) :
    Holds m w f.toNNF ↔ Holds m w f :=
  (nnf_basic_and_holds hb).2.2.1 w

theorem holds_pushNeg {m : Model} {w : World} {f : Formula} (hb : f.isBasic = true) :
    Holds m w f.pushNeg ↔ ¬ Holds m w f :=
  (nnf_basic_and_holds hb).2.2.2 w

/-- `toNNF` does not change what the model checker returns. -/
theorem satisfies_toNNF {m : Model} {w : World} {f : Formula} (hwf : WellFormed m)
    (hw : w ∈ m.frame.worlds) (hb : f.isBasic = true) :
    satisfies m w f.toNNF = satisfies m w f := by
  obtain ⟨b, hs, hP⟩ := satisfies_correct hwf hw hb
  obtain ⟨b', hs', hP'⟩ := satisfies_correct hwf hw (isBasic_toNNF hb)
  rw [hs, hs']
  congr 1
  rw [holds_toNNF hb] at hP'
  cases b <;> cases b' <;> simp_all

end GamenProofs
