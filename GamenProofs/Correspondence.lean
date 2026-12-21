import GamenProofs.Bridge
import Gamen.FrameProperties

/-!
# GamenProofs.Correspondence

Validity and frame correspondence for the basic modal language, B&D
Chapters 1–2 (edition pinned in `notes/bd-edition.md`):

* Proposition 1.19 (schema K is valid) and a model-level form of
  Proposition 1.13 (necessitation);
* the five properties of B&D Table 2.1 as `Prop`s, each proved equal to
  the executable check in `Gamen.FrameProperties` (`isReflexive_iff`, …);
* Theorem 2.1: if R has the property, every instance of the schema is
  true in the model;
* Theorem 2.6: if the formula is valid in a frame (Definition 2.4), the
  frame has the property. Together with Theorem 2.1 this is Definition
  2.5's "the formula defines the class of frames" (`defines_T`, …).

Theorem 2.6's valuations: T and 4 follow B&D (`V(p)` = the successors of
the world in question). D uses the same valuation. For B and 5, B&D argue
by contraposition with `V(p)` = "worlds not seen from …"; here the proof
is direct, with `V(p)` a single world, which needs no set complement.
-/

namespace GamenProofs

open Gamen

-- --------------------------------------------------------------------
-- Std facts not in Std's public API
-- --------------------------------------------------------------------

/-- `TreeSet.all` is `List.all` over `toList`. Std 4.34 has no public
lemma for `TreeSet.all`; this goes through its internal tree model. -/
theorem treeSet_all_eq_toList_all {α : Type} {cmp : α → α → Ordering}
    (t : Std.TreeSet α cmp) (p : α → Bool) : t.all p = t.toList.all p := by
  simp only [Std.TreeSet.all, Std.TreeSet.toList, Std.TreeMap.all, Std.TreeMap.keys,
    Std.DTreeMap.all, Std.DTreeMap.keys, Std.DTreeMap.Internal.Impl.all_eq_all_toListModel,
    Std.DTreeMap.Internal.Impl.keys_eq_keys, Std.Internal.List.keys_eq_map, List.all_map]
  rfl

theorem treeSet_all_eq_true {t : Std.TreeSet World} {p : World → Bool} :
    t.all p = true ↔ ∀ x ∈ t, p x = true := by
  rw [treeSet_all_eq_toList_all]
  simp [List.all_eq_true, Std.TreeSet.mem_toList]

/-- The derived `Ord Atom` compares names. -/
theorem atom_compare_eq (a b : Atom) : compare a b = compare a.name b.name := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  show (compare a b).then Ordering.eq = compare a b
  cases compare a b <;> rfl

scoped instance : Std.OrientedCmp (compare : Atom → Atom → Ordering) where
  eq_swap := by
    intro a b; rw [atom_compare_eq, atom_compare_eq]; exact Std.OrientedCmp.eq_swap

scoped instance : Std.TransCmp (compare : Atom → Atom → Ordering) where
  isLE_trans := by
    intro a b c; simp only [atom_compare_eq]; exact Std.TransCmp.isLE_trans

theorem mem_singleton {w v : World} : v ∈ (∅ : Std.TreeSet World).insert w ↔ v = w := by
  rw [Std.TreeSet.mem_insert]
  constructor
  · rintro (h | h)
    · exact (Std.LawfulEqCmp.eq_of_compare h).symm
    · simp at h
  · rintro rfl; exact .inl (Std.ReflCmp.compare_self)

-- --------------------------------------------------------------------
-- B&D Table 2.1: the five properties, and the executable checks
-- --------------------------------------------------------------------

/-- Serial (B&D Table 2.1, D). -/
def SerialP (fr : Frame) : Prop := ∀ w ∈ fr.worlds, ∃ v, v ∈ fr.accessible w
/-- Reflexive (B&D Table 2.1, T). -/
def ReflexiveP (fr : Frame) : Prop := ∀ w ∈ fr.worlds, w ∈ fr.accessible w
/-- Symmetric (B&D Table 2.1, B). -/
def SymmetricP (fr : Frame) : Prop :=
  ∀ w ∈ fr.worlds, ∀ v ∈ fr.accessible w, w ∈ fr.accessible v
/-- Transitive (B&D Table 2.1, 4). -/
def TransitiveP (fr : Frame) : Prop :=
  ∀ w ∈ fr.worlds, ∀ v ∈ fr.accessible w, ∀ u ∈ fr.accessible v, u ∈ fr.accessible w
/-- Euclidean (B&D Table 2.1, 5). -/
def EuclideanP (fr : Frame) : Prop :=
  ∀ w ∈ fr.worlds, ∀ u ∈ fr.accessible w, ∀ v ∈ fr.accessible w, v ∈ fr.accessible u

theorem isSerial_iff {fr : Frame} : isSerial fr = true ↔ SerialP fr := by
  simp only [isSerial, treeSet_all_eq_true, SerialP, Bool.not_eq_true',
    Std.TreeSet.isEmpty_eq_false_iff_exists_mem]

theorem isReflexive_iff {fr : Frame} : isReflexive fr = true ↔ ReflexiveP fr := by
  simp only [isReflexive, reflexiveOn, treeSet_all_eq_true, Std.TreeSet.contains_iff_mem,
    ReflexiveP, Frame.accessible]

theorem isSymmetric_iff {fr : Frame} : isSymmetric fr = true ↔ SymmetricP fr := by
  simp only [isSymmetric, symmetricOn, treeSet_all_eq_true, Std.TreeSet.contains_iff_mem,
    SymmetricP, Frame.accessible]

theorem isTransitive_iff {fr : Frame} : isTransitive fr = true ↔ TransitiveP fr := by
  simp only [isTransitive, transitiveOn, subsetOf, treeSet_all_eq_true,
    Std.TreeSet.contains_iff_mem, TransitiveP, Frame.accessible]

theorem isEuclidean_iff {fr : Frame} : isEuclidean fr = true ↔ EuclideanP fr := by
  simp only [isEuclidean, subsetOf, treeSet_all_eq_true, Std.TreeSet.contains_iff_mem,
    EuclideanP]

-- --------------------------------------------------------------------
-- Chapter 1: K and necessitation
-- --------------------------------------------------------------------

/-- B&D Proposition 1.19: every instance of K, □(A → B) → (□A → □B), is
true at every world of every model. -/
theorem k_valid {m : Model} {w : World} {A B : Formula} :
    Holds m w (.implies (.box (.implies A B)) (.implies (.box A) (.box B))) := by
  rw [holds_implies]; intro hab
  rw [holds_implies]; intro ha v hv
  exact holds_implies.mp (hab v hv) (ha v hv)

/-- B&D Proposition 1.13, for one model: if A is true in a well-formed
model, so is □A. -/
theorem necessitation {m : Model} {A : Formula} (hwf : WellFormed m)
    (h : ∀ w ∈ m.frame.worlds, Holds m w A) : ∀ w ∈ m.frame.worlds, Holds m w (.box A) :=
  fun w hw v hv => h v (hwf w v hw hv)

-- --------------------------------------------------------------------
-- Theorem 2.1: property ⇒ every instance true
-- --------------------------------------------------------------------

theorem table21_D {m : Model} {A : Formula} (h : SerialP m.frame) :
    ∀ w ∈ m.frame.worlds, Holds m w (.implies (.box A) (.diamond A)) := by
  intro w hw; rw [holds_implies]; intro hbox
  obtain ⟨v, hv⟩ := h w hw
  exact ⟨v, hv, hbox v hv⟩

theorem table21_T {m : Model} {A : Formula} (h : ReflexiveP m.frame) :
    ∀ w ∈ m.frame.worlds, Holds m w (.implies (.box A) A) := by
  intro w hw; rw [holds_implies]; intro hbox
  exact hbox w (h w hw)

theorem table21_B {m : Model} {A : Formula} (h : SymmetricP m.frame) :
    ∀ w ∈ m.frame.worlds, Holds m w (.implies A (.box (.diamond A))) := by
  intro w hw; rw [holds_implies]; intro ha v hv
  exact ⟨w, h w hw v hv, ha⟩

theorem table21_four {m : Model} {A : Formula} (h : TransitiveP m.frame) :
    ∀ w ∈ m.frame.worlds, Holds m w (.implies (.box A) (.box (.box A))) := by
  intro w hw; rw [holds_implies]; intro hbox v hv u hu
  exact hbox u (h w hw v hv u hu)

theorem table21_five {m : Model} {A : Formula} (h : EuclideanP m.frame) :
    ∀ w ∈ m.frame.worlds, Holds m w (.implies (.diamond A) (.box (.diamond A))) := by
  intro w hw; rw [holds_implies]
  rintro ⟨u, hu, ha⟩ v hv
  exact ⟨u, h w hw v hv u hu, ha⟩

-- --------------------------------------------------------------------
-- Definition 2.4 and Theorem 2.6: valid in the frame ⇒ property
-- --------------------------------------------------------------------

/-- B&D Definition 2.4: A is valid in the frame F if it is true at every
world of every model based on F. -/
def ValidInFrame (fr : Frame) (f : Formula) : Prop :=
  ∀ val : Std.TreeMap Atom (Std.TreeSet World), ∀ w ∈ fr.worlds, Holds ⟨fr, val⟩ w f

/-- The valuation making `p` true exactly on `S`. -/
def valP (S : Std.TreeSet World) : Std.TreeMap Atom (Std.TreeSet World) :=
  (∅ : Std.TreeMap Atom (Std.TreeSet World)).insert ⟨"p"⟩ S

theorem holds_p_valP {fr : Frame} {S : Std.TreeSet World} {w : World} :
    Holds ⟨fr, valP S⟩ w (.atom "p") ↔ w ∈ S := by
  simp only [Holds, valP, Std.TreeMap.getD_insert_self]

local notation "pp" => Formula.atom "p"

theorem thm26_D {fr : Frame} (h : ValidInFrame fr (.implies (.box pp) (.diamond pp))) :
    SerialP fr := by
  intro w hw
  have := holds_implies.mp (h (valP (fr.accessible w)) w hw)
    (fun v hv => holds_p_valP.mpr hv)
  obtain ⟨v, hv, _⟩ := this
  exact ⟨v, hv⟩

theorem thm26_T {fr : Frame} (h : ValidInFrame fr (.implies (.box pp) pp)) :
    ReflexiveP fr := by
  intro w hw
  exact holds_p_valP.mp (holds_implies.mp (h (valP (fr.accessible w)) w hw)
    (fun v hv => holds_p_valP.mpr hv))

theorem thm26_B {fr : Frame} (h : ValidInFrame fr (.implies pp (.box (.diamond pp)))) :
    SymmetricP fr := by
  intro w hw v hv
  have := holds_implies.mp (h (valP ((∅ : Std.TreeSet World).insert w)) w hw)
    (holds_p_valP.mpr (mem_singleton.mpr rfl))
  obtain ⟨u, hu, hp⟩ := this v hv
  have : u = w := mem_singleton.mp (holds_p_valP.mp hp)
  exact this ▸ hu

theorem thm26_four {fr : Frame} (h : ValidInFrame fr (.implies (.box pp) (.box (.box pp)))) :
    TransitiveP fr := by
  intro w hw v hv u hu
  exact holds_p_valP.mp (holds_implies.mp (h (valP (fr.accessible w)) w hw)
    (fun x hx => holds_p_valP.mpr hx) v hv u hu)

theorem thm26_five {fr : Frame}
    (h : ValidInFrame fr (.implies (.diamond pp) (.box (.diamond pp)))) : EuclideanP fr := by
  intro w hw u hu v hv
  have := holds_implies.mp (h (valP ((∅ : Std.TreeSet World).insert v)) w hw)
    ⟨v, hv, holds_p_valP.mpr (mem_singleton.mpr rfl)⟩
  obtain ⟨x, hx, hp⟩ := this u hu
  have : x = v := mem_singleton.mp (holds_p_valP.mp hp)
  exact this ▸ hx

-- --------------------------------------------------------------------
-- Definition 2.5: each formula defines its class of frames
-- --------------------------------------------------------------------

theorem defines_D {fr : Frame} :
    SerialP fr ↔ ValidInFrame fr (.implies (.box pp) (.diamond pp)) :=
  ⟨fun h val => table21_D (m := ⟨fr, val⟩) h, thm26_D⟩

theorem defines_T {fr : Frame} : ReflexiveP fr ↔ ValidInFrame fr (.implies (.box pp) pp) :=
  ⟨fun h val => table21_T (m := ⟨fr, val⟩) h, thm26_T⟩

theorem defines_B {fr : Frame} :
    SymmetricP fr ↔ ValidInFrame fr (.implies pp (.box (.diamond pp))) :=
  ⟨fun h val => table21_B (m := ⟨fr, val⟩) h, thm26_B⟩

theorem defines_four {fr : Frame} :
    TransitiveP fr ↔ ValidInFrame fr (.implies (.box pp) (.box (.box pp))) :=
  ⟨fun h val => table21_four (m := ⟨fr, val⟩) h, thm26_four⟩

theorem defines_five {fr : Frame} :
    EuclideanP fr ↔ ValidInFrame fr (.implies (.diamond pp) (.box (.diamond pp))) :=
  ⟨fun h val => table21_five (m := ⟨fr, val⟩) h, thm26_five⟩

-- --------------------------------------------------------------------
-- Back to the executable checker
-- --------------------------------------------------------------------

/-- Theorem 2.1 for T, stated for the model checker: in a well-formed
model whose frame passes `isReflexive`, `satisfies` returns `true` for
every instance □A → A, at every world. -/
theorem satisfies_T {m : Model} {w : World} {A : Formula} (hwf : WellFormed m)
    (hw : w ∈ m.frame.worlds) (hb : A.isBasic = true) (h : isReflexive m.frame = true) :
    satisfies m w (.implies (.box A) A) = .ok true :=
  (satisfies_eq_true_iff hwf hw (by simp [Formula.isBasic, hb])).mpr
    (table21_T (isReflexive_iff.mp h) w hw)

end GamenProofs
