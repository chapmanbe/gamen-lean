import GamenProofs.Spec

/-!
# GamenProofs.WellFormed

`mkFrame` and `mkModel` only build well-formed models: every successor of
a world is a world. So the `WellFormed` hypothesis of
`GamenProofs.satisfies_correct` holds for every model a caller can build
through them (`mkFrame` rejects an edge with an endpoint outside the world
set; this proves the rejection is complete).
-/

namespace GamenProofs

open Gamen

/-- A `for` loop in `Except` whose body either continues (and certifies
`P x`) or fails: if the loop succeeds, `P` holds for every element. -/
theorem forIn_ok_all {α ε : Type} {P : α → Prop}
    {body : α → PUnit → Except ε (ForInStep PUnit)}
    (hbody : ∀ x s r, body x s = .ok r → r = .yield PUnit.unit ∧ P x) :
    ∀ {l : List α} {v : PUnit}, forIn l PUnit.unit body = .ok v → ∀ x ∈ l, P x
  | [], _, _, x, hx => by simp at hx
  | y :: ys, v, h, x, hx => by
    rw [List.forIn_cons] at h
    cases hy : body y PUnit.unit with
    | error e => rw [hy] at h; cases h
    | ok r =>
      obtain ⟨rfl, hPy⟩ := hbody y _ r hy
      rw [hy] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hPy
      · exact forIn_ok_all hbody (l := ys) h x hx

/-- The successor map that `mkFrame` folds up holds only second components
of edges, beyond what the starting map held. -/
theorem foldl_insert_succ {P : World → Prop} :
    ∀ {rels : List (World × World)} {m0 : Std.TreeMap World (Std.TreeSet World)},
      (∀ k v, v ∈ m0.getD k ∅ → P v) → (∀ e ∈ rels, P e.2) →
      ∀ k v, v ∈ (rels.foldl (fun m x => m.insert x.1 ((m.getD x.1 ∅).insert x.2)) m0).getD k ∅ →
        P v
  | [], _, h0, _ => by simpa using h0
  | e :: es, m0, h0, hrels => by
    simp only [List.foldl_cons]
    refine foldl_insert_succ (rels := es) ?_ (fun e' he' => hrels e' (by simp [he']))
    intro k v hv
    rw [Std.TreeMap.getD_insert] at hv
    split at hv
    · rw [Std.TreeSet.mem_insert] at hv
      rcases hv with hv | hv
      · have : e.2 = v := Std.LawfulEqCmp.eq_of_compare hv
        exact this ▸ hrels e (by simp)
      · exact h0 _ v hv
    · exact h0 k v hv

/-- Every edge of a frame built by `mkFrame` ends at a world of the frame
(no `w ∈ worlds` premise needed). -/
theorem mkFrame_wellFormed {ws : List World} {rels : List (World × World)} {fr : Frame}
    (h : mkFrame ws rels = .ok fr) : ∀ w v, v ∈ fr.accessible w → v ∈ fr.worlds := by
  unfold mkFrame at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v heq
    cases h
    have hall := forIn_ok_all
      (P := fun x : World × World => x.2 ∈ Std.TreeSet.ofList ws compare)
      (fun x s r hx => by
        split at hx
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact ⟨by cases hx; rfl, Std.TreeSet.contains_iff_mem.mp hc.2⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at hx) heq
    intro w v hv
    exact foldl_insert_succ (m0 := ∅) (fun k v hv => by simp at hv) hall w v hv

/-- `mkModel` over a frame from `mkFrame` satisfies `WellFormed`. -/
theorem mkModel_wellFormed {ws : List World} {rels : List (World × World)} {fr : Frame}
    {vals : List (String × List World)} (h : mkFrame ws rels = .ok fr) :
    WellFormed (mkModel fr vals) :=
  fun w v _ hv => mkFrame_wellFormed h w v hv

end GamenProofs
