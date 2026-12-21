import Gamen.Tableau

/-!
# GamenProofs.Order

The orders the library keys its `TreeSet`s and `TreeMap`s on are lawful:
`Std.TransCmp` and `Std.LawfulEqCmp` instances for `compare` on `Atom`,
`Formula`, `Sign`, `Prefix` and `PrefixedFormula`. Without them no Std
lemma about `insert`, `contains` or `toList` applies to a `Branch`.

`Formula`'s order is the hand-written `Formula.cmp` (a derived `compare` on
a recursive type is `opaque` in Lean, so it could not be reasoned about).
The others are derived on non-recursive types and can be unfolded.

The instances are `scoped` to `GamenProofs`.
-/

namespace GamenProofs

open Gamen

-- --------------------------------------------------------------------
-- `Ordering.then`, lexicographically
-- --------------------------------------------------------------------

theorem then_eq_eq {a b : Ordering} : a.then b = .eq ↔ a = .eq ∧ b = .eq := by
  cases a <;> cases b <;> simp [Ordering.then]

theorem then_swap {a b : Ordering} : (a.then b).swap = a.swap.then b.swap := by
  cases a <;> cases b <;> rfl

/-- Transitivity of a lexicographic comparison whose first component `c`
is lawful (`heq`, `hsw`) and transitive on `x, y, z` (`htr`); the rest
(`o₁, o₂, o₃`) only has to be transitive when the first components are
equal. -/
theorem lex_isLE_trans {α : Type} {c : α → α → Ordering}
    (heq : ∀ a b, c a b = .eq → a = b) (hsw : ∀ a b, c a b = (c b a).swap)
    {x y z : α} (htr : (c x y).isLE → (c y z).isLE → (c x z).isLE)
    {o₁ o₂ o₃ : Ordering} (hrest : x = y → y = z → o₁.isLE → o₂.isLE → o₃.isLE) :
    ((c x y).then o₁).isLE → ((c y z).then o₂).isLE → ((c x z).then o₃).isLE := by
  intro h1 h2
  -- When `c x z` is not `.eq`, its `isLE` decides; when it is, `x = z`.
  have hxz_lt : (c x y).isLE → (c y z).isLE → (c x y ≠ .eq ∨ c y z ≠ .eq) → c x z = .lt := by
    intro a b hne
    have hle := htr a b
    cases hcxz : c x z with
    | lt => rfl
    | gt => rw [hcxz] at hle; simp at hle
    | eq =>
      have := heq x z hcxz; subst this
      rw [hsw x y] at a hne
      cases hyx : c y x <;> simp [hyx, Ordering.swap] at a b hne
  cases hxy : c x y with
  | gt => rw [hxy] at h1; simp [Ordering.then] at h1
  | lt =>
    have hyz : (c y z).isLE := by
      cases hyz : c y z with
      | gt => rw [hyz] at h2; simp [Ordering.then] at h2
      | _ => rfl
    rw [hxz_lt (by simp [hxy]) hyz (.inl (by simp [hxy]))]; rfl
  | eq =>
    have := heq x y hxy; subst this
    rw [hxy] at h1
    simp only [Ordering.then] at h1
    cases hyz : c x z with
    | gt => rw [hyz] at h2; simp [Ordering.then] at h2
    | lt => rfl
    | eq =>
      have := heq x z hyz; subst this
      rw [hyz] at h2; simp only [Ordering.then] at h2 ⊢
      exact hrest rfl rfl h1 h2

-- --------------------------------------------------------------------
-- Atom
-- --------------------------------------------------------------------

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

theorem atom_compare_eq_iff {a b : Atom} : compare a b = .eq ↔ a = b := by
  rw [atom_compare_eq]
  constructor
  · intro h; cases a; cases b; simp only [Atom.mk.injEq]; exact Std.LawfulEqCmp.eq_of_compare h
  · rintro rfl; exact Std.ReflCmp.compare_self

scoped instance : Std.LawfulEqCmp (compare : Atom → Atom → Ordering) where
  eq_of_compare := atom_compare_eq_iff.mp

-- --------------------------------------------------------------------
-- Formula
-- --------------------------------------------------------------------

/-- Different constructors compare by constructor index. -/
theorem cmp_of_ne {f g : Formula} (h : f.ctorIdx ≠ g.ctorIdx) :
    Formula.cmp f g = compare f.ctorIdx g.ctorIdx := by
  cases f <;> cases g <;> first | rfl | exact absurd rfl h

theorem ctorIdx_eq_of_eq {f g : Formula} (h : f = g) : f.ctorIdx = g.ctorIdx := h ▸ rfl

theorem cmp_eq_iff_of_ne {f g : Formula} (hidx : f.ctorIdx ≠ g.ctorIdx) :
    Formula.cmp f g = .eq ↔ f = g := by
  rw [cmp_of_ne hidx, Std.LawfulEqCmp.compare_eq_iff_eq]
  exact ⟨fun h => absurd h hidx, fun h => absurd (ctorIdx_eq_of_eq h) hidx⟩

theorem cmp_eq_iff : ∀ {f g : Formula}, Formula.cmp f g = .eq ↔ f = g := by
  intro f
  induction f <;> intro g <;> cases g <;>
    first
    | (apply cmp_eq_iff_of_ne; simp [Formula.ctorIdx]; done)
    | simp_all [Formula.cmp, Std.LawfulEqCmp.compare_eq_iff_eq]

theorem formula_compare_eq_iff {f g : Formula} : compare f g = .eq ↔ f = g := cmp_eq_iff

/-- Orientation, stated so the induction hypothesis rewrites in one
direction only. -/
theorem swap_of_ne {f g : Formula} (hidx : f.ctorIdx ≠ g.ctorIdx) :
    (Formula.cmp g f).swap = Formula.cmp f g := by
  rw [cmp_of_ne hidx, cmp_of_ne (Ne.symm hidx)]; exact Std.OrientedCmp.eq_swap.symm

theorem cmp_swap_rev : ∀ {f g : Formula}, (Formula.cmp g f).swap = Formula.cmp f g := by
  intro f
  induction f <;> intro g <;> cases g <;>
    first
    | (apply swap_of_ne; simp [Formula.ctorIdx]; done)
    | simp_all [Formula.cmp, then_swap, ← Std.OrientedCmp.eq_swap]

theorem cmp_swap {f g : Formula} : Formula.cmp f g = (Formula.cmp g f).swap := cmp_swap_rev.symm

theorem formula_compare_swap {f g : Formula} : compare f g = (compare g f).swap := cmp_swap

theorem nat_le_of_isLE {i j : Nat} (h : (compare i j).isLE) : i ≤ j := by
  cases hc : compare i j with
  | lt => exact Nat.le_of_lt (Nat.compare_eq_lt.mp hc)
  | eq => exact Nat.le_of_eq (Nat.compare_eq_eq.mp hc)
  | gt => rw [hc] at h; simp at h

theorem idx_le_of_isLE {f g : Formula} (h : (Formula.cmp f g).isLE) : f.ctorIdx ≤ g.ctorIdx := by
  by_cases hidx : f.ctorIdx = g.ctorIdx
  · exact Nat.le_of_eq hidx
  · rw [cmp_of_ne hidx] at h; exact nat_le_of_isLE h

/-- Transitivity when the three constructors are not all the same: the
constructor indices decide. -/
theorem trans_of_idx {f g h : Formula} (hne : ¬ (f.ctorIdx = g.ctorIdx ∧ g.ctorIdx = h.ctorIdx))
    (h1 : (Formula.cmp f g).isLE) (h2 : (Formula.cmp g h).isLE) : (Formula.cmp f h).isLE := by
  have a := idx_le_of_isLE h1
  have b := idx_le_of_isLE h2
  have hlt : f.ctorIdx < h.ctorIdx := by omega
  rw [cmp_of_ne (Nat.ne_of_lt hlt), Nat.compare_eq_lt.mpr hlt]; rfl

theorem lex_formula {x y z : Formula} {o₁ o₂ o₃ : Ordering}
    (htr : (Formula.cmp x y).isLE → (Formula.cmp y z).isLE → (Formula.cmp x z).isLE)
    (hrest : x = y → y = z → o₁.isLE → o₂.isLE → o₃.isLE) :
    ((Formula.cmp x y).then o₁).isLE → ((Formula.cmp y z).then o₂).isLE →
      ((Formula.cmp x z).then o₃).isLE :=
  lex_isLE_trans (fun _ _ => cmp_eq_iff.mp) (fun _ _ => cmp_swap) htr hrest

theorem lex_inst {α : Type} [Ord α] [Std.TransCmp (compare : α → α → Ordering)]
    [Std.LawfulEqCmp (compare : α → α → Ordering)] {x y z : α} {o₁ o₂ o₃ : Ordering}
    (hrest : x = y → y = z → o₁.isLE → o₂.isLE → o₃.isLE) :
    ((compare x y).then o₁).isLE → ((compare y z).then o₂).isLE →
      ((compare x z).then o₃).isLE :=
  lex_isLE_trans (fun _ _ h => Std.LawfulEqCmp.eq_of_compare h) (fun _ _ => Std.OrientedCmp.eq_swap)
    Std.TransCmp.isLE_trans hrest

theorem cmp_isLE_trans : ∀ {f g h : Formula},
    (Formula.cmp f g).isLE → (Formula.cmp g h).isLE → (Formula.cmp f h).isLE := by
  intro f
  induction f <;> intro g h h1 h2 <;> cases g <;>
    first
    | (apply trans_of_idx _ h1 h2; simp [Formula.ctorIdx]; done)
    | (cases h <;>
        first
        | (apply trans_of_idx _ h1 h2; simp [Formula.ctorIdx]; done)
        | (simp only [Formula.cmp] at h1 h2 ⊢
           first
           | rfl
           | exact Std.TransCmp.isLE_trans h1 h2
           | (apply_assumption <;> assumption)
           | (refine lex_formula (fun a b => ?_) (fun _ _ a b => ?_) h1 h2 <;>
                (apply_assumption <;> assumption))
           | (refine lex_inst (fun _ _ a b => ?_) h1 h2
              first
              | (apply_assumption <;> assumption)
              | (refine lex_inst (fun _ _ a b => ?_) a b; (apply_assumption <;> assumption))
              | (refine lex_formula (fun a b => ?_) (fun _ _ a b => ?_) a b <;>
                   (apply_assumption <;> assumption)))))

theorem formula_compare_isLE_trans {f g h : Formula} :
    (compare f g).isLE → (compare g h).isLE → (compare f h).isLE := cmp_isLE_trans

scoped instance : Std.OrientedCmp (compare : Formula → Formula → Ordering) where
  eq_swap := formula_compare_swap

scoped instance : Std.TransCmp (compare : Formula → Formula → Ordering) where
  isLE_trans := formula_compare_isLE_trans

scoped instance : Std.LawfulEqCmp (compare : Formula → Formula → Ordering) where
  eq_of_compare := formula_compare_eq_iff.mp
  compare_self := formula_compare_eq_iff.mpr rfl

-- --------------------------------------------------------------------
-- Sign, Prefix, PrefixedFormula (derived on non-recursive types)
-- --------------------------------------------------------------------

theorem sign_compare_eq_iff {a b : Sign} : compare a b = .eq ↔ a = b := by
  cases a <;> cases b <;> decide

theorem sign_compare_swap {a b : Sign} : compare a b = (compare b a).swap := by
  cases a <;> cases b <;> rfl

theorem sign_compare_isLE_trans {a b c : Sign} :
    (compare a b).isLE → (compare b c).isLE → (compare a c).isLE := by
  cases a <;> cases b <;> cases c <;> decide

scoped instance : Std.OrientedCmp (compare : Sign → Sign → Ordering) where
  eq_swap := sign_compare_swap
scoped instance : Std.TransCmp (compare : Sign → Sign → Ordering) where
  isLE_trans := sign_compare_isLE_trans
scoped instance : Std.LawfulEqCmp (compare : Sign → Sign → Ordering) where
  eq_of_compare := sign_compare_eq_iff.mp
  compare_self := sign_compare_eq_iff.mpr rfl

/-- The derived `Ord Prefix` compares paths. -/
theorem prefix_compare_eq (a b : Prefix) : compare a b = compare a.path b.path := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  show (compare a b).then Ordering.eq = compare a b
  cases compare a b <;> rfl

scoped instance : Std.OrientedCmp (compare : Prefix → Prefix → Ordering) where
  eq_swap := by intro a b; rw [prefix_compare_eq, prefix_compare_eq]; exact Std.OrientedCmp.eq_swap
scoped instance : Std.TransCmp (compare : Prefix → Prefix → Ordering) where
  isLE_trans := by intro a b c; simp only [prefix_compare_eq]; exact Std.TransCmp.isLE_trans

theorem prefix_compare_eq_iff {a b : Prefix} : compare a b = .eq ↔ a = b := by
  rw [prefix_compare_eq, Std.LawfulEqCmp.compare_eq_iff_eq]
  cases a; cases b; simp

scoped instance : Std.LawfulEqCmp (compare : Prefix → Prefix → Ordering) where
  eq_of_compare := prefix_compare_eq_iff.mp
  compare_self := prefix_compare_eq_iff.mpr rfl

/-- The derived `Ord PrefixedFormula` is lexicographic: prefix, sign, formula. -/
theorem pf_compare_eq (p q : PrefixedFormula) : compare p q =
    (compare p.pfx q.pfx).then ((compare p.sign q.sign).then (compare p.formula q.formula)) := by
  obtain ⟨a, s, f⟩ := p; obtain ⟨b, t, g⟩ := q
  show (compare a b).then ((compare s t).then ((compare f g).then Ordering.eq)) = _
  cases compare f g <;> rfl

theorem pf_compare_eq_iff {p q : PrefixedFormula} : compare p q = .eq ↔ p = q := by
  rw [pf_compare_eq, then_eq_eq, then_eq_eq, prefix_compare_eq_iff, sign_compare_eq_iff,
    formula_compare_eq_iff]
  cases p; cases q; simp

theorem pf_compare_swap {p q : PrefixedFormula} : compare p q = (compare q p).swap := by
  rw [pf_compare_eq, pf_compare_eq, then_swap, then_swap, ← Std.OrientedCmp.eq_swap,
    ← Std.OrientedCmp.eq_swap, ← Std.OrientedCmp.eq_swap]

theorem pf_compare_isLE_trans {p q r : PrefixedFormula} :
    (compare p q).isLE → (compare q r).isLE → (compare p r).isLE := by
  simp only [pf_compare_eq]
  exact lex_inst fun _ _ => lex_inst fun _ _ => Std.TransCmp.isLE_trans

scoped instance : Std.OrientedCmp (compare : PrefixedFormula → PrefixedFormula → Ordering) where
  eq_swap := pf_compare_swap
scoped instance : Std.TransCmp (compare : PrefixedFormula → PrefixedFormula → Ordering) where
  isLE_trans := pf_compare_isLE_trans
scoped instance : Std.LawfulEqCmp (compare : PrefixedFormula → PrefixedFormula → Ordering) where
  eq_of_compare := pf_compare_eq_iff.mp
  compare_self := pf_compare_eq_iff.mpr rfl

-- --------------------------------------------------------------------
-- Lawful `BEq` (derived `BEq` is structural, but Lean derives no
-- `LawfulBEq` unless asked)
-- --------------------------------------------------------------------

deriving instance ReflBEq, LawfulBEq for Sign
deriving instance ReflBEq, LawfulBEq for Atom
deriving instance ReflBEq, LawfulBEq for Formula

deriving instance ReflBEq, LawfulBEq for Prefix
deriving instance ReflBEq, LawfulBEq for PrefixedFormula

scoped instance : Std.LawfulBEqCmp (compare : Prefix → Prefix → Ordering) where
  compare_eq_iff_beq := by intro a b; rw [prefix_compare_eq_iff, beq_iff_eq]
scoped instance : Std.LawfulBEqCmp (compare : PrefixedFormula → PrefixedFormula → Ordering) where
  compare_eq_iff_beq := by intro a b; rw [pf_compare_eq_iff, beq_iff_eq]

theorem formula_beq_iff {a b : Formula} : (a == b) = true ↔ a = b := beq_iff_eq
theorem sign_beq_iff {a b : Sign} : (a == b) = true ↔ a = b := beq_iff_eq

end GamenProofs
