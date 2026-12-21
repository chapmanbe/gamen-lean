import Gamen.Semantics

/-!
# GamenProofs.Spec

A proof-only specification of truth at a world, written straight from
B&D Definition 1.7 (edition pinned in `notes/bd-edition.md`), for the
basic modal language of B&D Definition 1.2 plus `↔` (Definition 1.3).

`Holds` is a `Prop`, not a program: it has no fuel, no `Except`, and
quantifies over accessible worlds directly. `GamenProofs.Bridge` proves
that the executable `Gamen.satisfies` agrees with it, so every theorem
proved here about `Holds` is also a theorem about the model checker.
-/

namespace Gamen

/-- The formula is in the basic modal language: B&D Definition 1.2
(⊥, atoms, ¬, ∧, ∨, →, □, ◇) plus `↔`, which Definition 1.3 defines as
an abbreviation. Every other constructor of `Formula` (temporal,
epistemic, STIT, deontic, ATL) makes this `false`. -/
def Formula.isBasic : Formula → Bool
  | .bot | .atomF _ => true
  | .not a | .box a | .diamond a => a.isBasic
  | .and l r | .or l r | .implies l r | .iff l r => l.isBasic && r.isBasic
  | _ => false

end Gamen

namespace GamenProofs

open Gamen

/-- Every world accessible from a world of the model is itself a world of
the model. `satisfies` checks that its world is in the model at every
recursive call, so without this a `□` or `◇` step can leave the model and
error. `mkFrame` always produces frames with this property
(`GamenProofs.mkModel_wellFormed`). -/
def WellFormed (m : Model) : Prop :=
  ∀ w v, w ∈ m.frame.worlds → v ∈ m.frame.accessible w → v ∈ m.frame.worlds

/-- B&D Definition 1.7: `Holds m w A` is M, w ⊩ A. Clause numbers are
B&D's. An atom missing from the valuation is false everywhere, matching
`satisfies`'s `getD a ∅`. `↔` is Definition 1.3's abbreviation
`(A → B) ∧ (B → A)`. Constructors outside the basic language are `False`;
theorems about `Holds` assume `isBasic`. -/
def Holds (m : Model) (w : World) : Formula → Prop
  | .bot => False                                                  -- 1
  | .atomF a => w ∈ m.valuation.getD a ∅                           -- 2
  | .not b => ¬ Holds m w b                                        -- 3
  | .and b c => Holds m w b ∧ Holds m w c                          -- 4
  | .or b c => Holds m w b ∨ Holds m w c                           -- 5
  | .implies b c => ¬ Holds m w b ∨ Holds m w c                    -- 6
  | .box b => ∀ v, v ∈ m.frame.accessible w → Holds m v b          -- 7
  | .diamond b => ∃ v, v ∈ m.frame.accessible w ∧ Holds m v b      -- 8
  | .iff b c => (Holds m w b → Holds m w c) ∧ (Holds m w c → Holds m w b)
  | _ => False

/-- Definition 1.3's abbreviation for `↔` is the biconditional. -/
theorem holds_iff_abbrev {m : Model} {w : World} {l r : Formula} :
    Holds m w (.iff l r) ↔ (Holds m w l ↔ Holds m w r) := by
  simp only [Holds]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Clause 6 read as material implication. -/
theorem holds_implies {m : Model} {w : World} {l r : Formula} :
    Holds m w (.implies l r) ↔ (Holds m w l → Holds m w r) := by
  simp only [Holds]
  constructor
  · rintro (h | h) hl
    · exact absurd hl h
    · exact h
  · intro h
    by_cases hl : Holds m w l
    · exact .inr (h hl)
    · exact .inl hl

end GamenProofs
