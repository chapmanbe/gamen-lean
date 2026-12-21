import Gamen.Formula

/-!
# `Formula.cmp` reproduces the derived order

`Gamen.Formula`'s `Ord` instance used to be `deriving Ord`. For a
recursive type Lean implements a derived `compare` as an `opaque`
function, so nothing about it can be proved; the hand-written
`Formula.cmp` replaced it (2026-12-21, for `GamenProofs`). The order must
not change: `abstractModal` numbers subformulas in `Ord` order, and every
`TreeSet Formula` iterates in it, so a different order would change
`gamen-validate` output.

This module re-derives the old instance under another name and checks the
two agree on every pair of depth ≤ 1 formulas over a small alphabet (so
equal and same-constructor pairs are frequent), and on deterministic
pseudo-random deep pairs where the second formula is a small mutation of
the first (so long equal prefixes are exercised).
-/

namespace FormulaOrderTests

open Gamen

namespace Ref
deriving instance Ord for Formula
/-- Captured right after deriving: the most recent instance wins. -/
def refOrd : Ord Formula := inferInstance
-- Demote the re-derived instance at once, so nothing after this point (here
-- or in files importing this one) resolves `compare` on `Formula` to it.
-- (`attribute [-instance]` does not remove a derived instance at Lean 4.34.)
attribute [instance 1] instOrdFormula_tests
end Ref

/-- The library's instance is in force again after `Ref`. -/
example : (inferInstance : Ord Formula) = ⟨Formula.cmp⟩ := rfl

/-- The old derived order. -/
def refCompare (f g : Formula) : Ordering := Ref.refOrd.compare f g

def leaves : List Formula := [.bot, .atom "p", .atom "q"]
def agents : List String := ["a", "b"]
def coalitions : List (List String) := [[], ["a"], ["a", "b"], ["b"]]

/-- Every constructor applied to arguments from `xs` (one level). -/
def oneLevel (xs : List Formula) : List Formula :=
  let un : List (Formula → Formula) :=
    [.not, .box, .diamond, .futureBox, .futureDiamond, .pastBox, .pastDiamond,
     .groupStit, .next]
  let bin : List (Formula → Formula → Formula) :=
    [.and, .or, .implies, .iff, .since, .until, .announce]
  let ag : List (String → Formula → Formula) :=
    [.knowledge, .belief, .stit, .choiceDiamond, .ought, .permitted]
  let co : List (List String → Formula → Formula) :=
    [.coalition, .canNext, .canAlways, .canEventually]
  (un.flatMap fun c => xs.map c) ++
  (bin.flatMap fun c => xs.flatMap fun l => xs.map (c l)) ++
  (ag.flatMap fun c => agents.flatMap fun a => xs.map (c a)) ++
  (co.flatMap fun c => coalitions.flatMap fun a => xs.map (c a)) ++
  ([-1, 0, 1].flatMap fun (k : Int) => agents.flatMap fun a => xs.map (.rankedBelief a k)) ++
  (coalitions.flatMap fun a => xs.flatMap fun l => xs.map (.canUntil a l))

def depthOne : List Formula := leaves ++ oneLevel leaves

/-- A small linear congruential generator, so the test is deterministic. -/
def next (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- A pseudo-random formula of depth ≤ `d`, and the new seed. -/
def genF : Nat → Nat → Formula × Nat
  | 0, s => (leaves.getD (s % leaves.length) .bot, next s)
  | d + 1, s =>
    let s1 := next s
    if s1 % 5 == 0 then (leaves.getD (s1 % 3) .bot, next s1) else
    let (l, s2) := genF d s1
    let (r, s3) := genF d s2
    let cs := oneLevel [l, r]
    (cs.getD (s3 % cs.length) l, next s3)

/-- Replace one random node of `f` (chosen by the seed) with `g`. -/
def mutate (f g : Formula) (s : Nat) : Formula :=
  if s % 4 == 0 then g else
  match f with
  | .not a => .not (mutate a g (s / 4))
  | .and l r => if s % 2 == 0 then .and (mutate l g (s / 4)) r else .and l (mutate r g (s / 4))
  | .box a => .box (mutate a g (s / 4))
  | .knowledge ag a => .knowledge ag (mutate a g (s / 4))
  | .canUntil c l r => .canUntil c l (mutate r g (s / 4))
  | x => x

def randomPairs (n : Nat) : List (Formula × Formula) := Id.run do
  let mut s := 42
  let mut out := []
  for _ in [0:n] do
    let (f, s1) := genF 4 s
    let (h, s2) := genF 2 s1
    out := (f, mutate f h s2) :: (f, h) :: out
    s := next s2
  return out

def agreeOn (pairs : List (Formula × Formula)) : Bool :=
  pairs.all fun (f, g) => Formula.cmp f g == refCompare f g

def cases : List (String × Bool) :=
  let d1 := depthOne
  [("Formula.cmp equals the derived order on all depth ≤ 1 pairs (" ++
      toString (d1.length * d1.length) ++ ")",
      agreeOn (d1.flatMap fun f => d1.map (f, ·))),
   ("Formula.cmp equals the derived order on 4000 random deep pairs",
      agreeOn (randomPairs 2000)),
   ("compare on Formula is Formula.cmp",
      (depthOne.take 60).all fun f => (depthOne.take 60).all fun g =>
        compare f g == Formula.cmp f g)]

end FormulaOrderTests
