import GamenProofs.Tableau.Step
import GamenProofs.Bridge

/-!
# GamenProofs.Tableau.Soundness

The K tableau prover is sound (B&D Theorem 6.6, Corollary 6.7): if
`tableauProves systemK` closes the tableau for `ps ⊢ c`, then `c` holds at
every world of every model where all of `ps` hold. As a corollary, the
executable entailment check `entails` agrees on every well-formed model.

The driver `buildTableau.go` keeps a list of branches. Each step replaces
one branch by the results of `applyAllRules`, which keep the invariants
and keep some branch satisfiable (`applyAllRules_K_sound`). A satisfiable
branch is never closed (`closed_unsat`), so the tableau never reports
`.closed` while one remains.
-/

namespace GamenProofs

open Gamen

theorem find_zip_get {l : List Branch} {p : Nat × Branch → Bool} {i : Nat} {b : Branch}
    (h : ((List.range l.length).zip l).find? p = some (i, b)) :
    ∃ hi : i < l.length, l[i] = b := by
  have hm := List.mem_of_find?_eq_some h
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hm
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [List.length_zip, List.length_range, Nat.min_self] at hk
  exact ⟨hk, rfl⟩

theorem mem_set_of_ne {l : List Branch} {i : Nat} {x y : Branch} (hx : x ∈ l)
    (hne : ∀ hi : i < l.length, x ≠ l[i]) : x ∈ l.set i y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  by_cases hji : i = j
  · subst hji; exact absurd rfl (hne hj)
  · exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [hji]⟩

theorem self_mem_set {l : List Branch} {i : Nat} {y : Branch} (hi : i < l.length) :
    y ∈ l.set i y :=
  List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩

theorem mem_splice {l nbs : List Branch} {i : Nat} {x : Branch}
    (h : x ∈ l.take i ++ nbs ++ l.drop (i + 1)) : x ∈ l ∨ x ∈ nbs := by
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inl (List.mem_of_mem_take h)
  · exact .inr h
  · exact .inl (List.mem_of_mem_drop h)

theorem mem_splice_of_ne {l nbs : List Branch} {i : Nat} (hi : i < l.length) {x : Branch}
    (hx : x ∈ l) (hne : x ≠ l[i]) : x ∈ l.take i ++ nbs ++ l.drop (i + 1) := by
  have hx' : x ∈ l.take i ++ l.drop i := by rw [List.take_append_drop]; exact hx
  rw [← List.getElem_cons_drop (h := hi)] at hx'
  simp only [List.mem_append, List.mem_cons] at hx' ⊢
  rcases hx' with h | h | h
  · exact .inl (.inl h)
  · exact absurd h hne
  · exact .inr h

theorem finished_ne_closed {bs : List Branch} (hinv : ∀ b ∈ bs, Inv b)
    (hs : ∃ b ∈ bs, SatBranch b) : buildTableau.finished bs ≠ .closed := by
  obtain ⟨b, hb, hsb⟩ := hs
  unfold buildTableau.finished
  split
  · rename_i hall
    exact absurd hsb (closed_unsat (hinv b hb) (List.all_eq_true.mp hall b hb))
  · intro h; cases h

/-- The driver never reports `.closed` while some branch is satisfiable
(the induction of B&D Theorem 6.6, over the step budget). -/
theorem go_sound : ∀ (fuel : Nat) (branches : List Branch) (sat : Std.TreeSet Nat compare)
    (ms : Nat), (∀ b ∈ branches, Inv b) → (∃ b ∈ branches, SatBranch b) →
    buildTableau.go systemK ms branches sat fuel ≠ .closed
  | 0, branches, sat, ms, hinv, hs => by
    unfold buildTableau.go
    split
    · exact finished_ne_closed hinv hs
    · intro h; cases h
  | fuel + 1, branches, sat, ms, hinv, hs => by
    unfold buildTableau.go
    split
    · exact finished_ne_closed hinv hs
    · rename_i idx b hfind
      -- `findExpandableBranch` is private to `Gamen.Tableau`; unfold it by `change`.
      change ((List.range branches.length).zip branches).find?
        (fun (i, b) => !b.isClosed && !sat.contains i) = some (idx, b) at hfind
      obtain ⟨hi, hb⟩ := find_zip_get hfind
      have hbinv : Inv b := hinv b (by rw [← hb]; exact List.getElem_mem hi)
      have step := applyAllRules_K_sound hbinv
      obtain ⟨c, hc, hcs⟩ := hs
      split
      · rename_i b' hb'
        rw [hb'] at step
        split
        · exact go_sound fuel _ _ ms hinv ⟨c, hc, hcs⟩
        · apply go_sound fuel _ _ ms
          · intro x hx
            rcases List.mem_or_eq_of_mem_set hx with hx | rfl
            · exact hinv x hx
            · exact step.1 _ (by simp)
          · by_cases e : c = b
            · subst e
              obtain ⟨d, hd, hds⟩ := step.2 hcs
              simp only [List.mem_singleton] at hd; subst hd
              exact ⟨_, self_mem_set hi, hds⟩
            · exact ⟨c, mem_set_of_ne hc fun _ => by rw [hb]; exact e, hcs⟩
      · apply go_sound fuel _ _ ms
        · intro x hx
          rcases mem_splice hx with hx | hx
          · exact hinv x hx
          · exact step.1 x hx
        · by_cases e : c = b
          · subst e
            obtain ⟨d, hd, hds⟩ := step.2 hcs
            exact ⟨d, by simp [hd], hds⟩
          · exact ⟨c, mem_splice_of_ne hi hc (by rw [hb]; exact e), hcs⟩

/-- **B&D Theorem 6.6** for the K prover: a tableau whose starting branch
is satisfiable does not close. -/
theorem buildTableau_K_sound {as : List PrefixedFormula} {n : Nat}
    (hi : Inv (Branch.ofList as)) (hs : SatBranch (Branch.ofList as)) :
    buildTableau systemK n as ≠ .closed := by
  unfold buildTableau
  exact go_sound n _ _ n (fun b hb => by simp only [List.mem_singleton] at hb; exact hb ▸ hi)
    ⟨_, by simp, hs⟩

theorem proofAssumptions_spec {ps : List Formula} {c : Formula} {pf : PrefixedFormula}
    (h : pf ∈ proofAssumptions ps c) :
    pf.pfx = .root ∧ ((∃ p ∈ ps, pf = pfTrue .root p) ∨ pf = pfFalse .root c) := by
  simp only [proofAssumptions, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ⟨p, hp, rfl⟩ | rfl
  · exact ⟨rfl, .inl ⟨p, hp, rfl⟩⟩
  · exact ⟨rfl, .inr rfl⟩

/-- **B&D Corollary 6.7** for the K prover: if the tableau for
`ps ⊢ c` closes, `c` holds wherever all of `ps` hold. -/
theorem tableauProves_K_sound {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemK n ps c = .definitely true) :
    ∀ (m : Model) (w : World), (∀ p ∈ ps, Holds m w p) → Holds m w c := by
  intro m w hp
  apply Classical.byContradiction
  intro hnc
  have hroot : ∀ pf ∈ proofAssumptions ps c, pf.pfx = .root :=
    fun _ hpf => (proofAssumptions_spec hpf).1
  have hbas : ∀ pf ∈ proofAssumptions ps c, pf.formula.isBasic = true := by
    intro pf hpf
    rcases (proofAssumptions_spec hpf).2 with ⟨p, hp', rfl⟩ | rfl
    · exact hps p hp'
    · exact hc
  have hsat : SatBranch (Branch.ofList (proofAssumptions ps c)) :=
    ⟨m, fun _ => w, satWith_ofList_root hroot fun pf hpf => by
      rcases (proofAssumptions_spec hpf).2 with ⟨p, hp', rfl⟩ | rfl
      · exact hp p hp'
      · exact hnc⟩
  have hcl : buildTableau systemK n (proofAssumptions ps c) = .closed := by
    unfold tableauProves at h
    split at h
    · assumption
    all_goals cases h
  exact buildTableau_K_sound (inv_ofList hroot hbas) hsat hcl

/-- B&D Corollary 6.7, consistency form: if the tableau for `fs` closes,
no world of any model makes all of `fs` true. -/
theorem tableauConsistent_K_sound {fs : List Formula} {n : Nat}
    (hb : ∀ p ∈ fs, p.isBasic = true)
    (h : tableauConsistent systemK n fs = .definitely false) :
    ¬ ∃ (m : Model) (w : World), ∀ p ∈ fs, Holds m w p := by
  rintro ⟨m, w, hp⟩
  have spec : ∀ pf ∈ fs.map (pfTrue .root), ∃ p ∈ fs, pf = pfTrue .root p := by
    intro pf hpf
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hpf
    exact ⟨p, hp', rfl⟩
  have hroot : ∀ pf ∈ fs.map (pfTrue .root), pf.pfx = .root := fun pf hpf => by
    obtain ⟨p, _, rfl⟩ := spec pf hpf; rfl
  have hbas : ∀ pf ∈ fs.map (pfTrue .root), pf.formula.isBasic = true := fun pf hpf => by
    obtain ⟨p, hp', rfl⟩ := spec pf hpf; exact hb p hp'
  have hsat : SatBranch (Branch.ofList (fs.map (pfTrue .root))) :=
    ⟨m, fun _ => w, satWith_ofList_root hroot fun pf hpf => by
      obtain ⟨p, hp', rfl⟩ := spec pf hpf; exact hp p hp'⟩
  have hcl : buildTableau systemK n (fs.map (pfTrue .root)) = .closed := by
    unfold tableauConsistent at h
    split at h
    · assumption
    all_goals cases h
  exact buildTableau_K_sound (inv_ofList hroot hbas) hsat hcl

/-- The executable check agrees: if the K tableau proves `ps ⊢ c`, then
`entails m ps c` (B&D Definition 1.23) returns `true` on every
well-formed model. -/
theorem tableauProves_K_entails {ps : List Formula} {c : Formula} {n : Nat}
    (hps : ∀ p ∈ ps, p.isBasic = true) (hc : c.isBasic = true)
    (h : tableauProves systemK n ps c = .definitely true) {m : Model} (hwf : WellFormed m) :
    entails m ps c = .ok true := by
  have hsound := tableauProves_K_sound hps hc h m
  obtain ⟨b, hb, hP⟩ := allM_correct
    (p := fun w => do
      if (← ps.allM (satisfies m w ·)) then satisfies m w c else return true)
    (P := fun w => (∀ p ∈ ps, Holds m w p) → Holds m w c)
    (l := m.frame.worlds.toList) fun w hw => by
      have hw' := Std.TreeSet.mem_toList.mp hw
      obtain ⟨bp, ep, iffp⟩ := allM_correct (p := (satisfies m w ·)) (P := (Holds m w ·))
        (l := ps) fun p hp => satisfies_correct hwf hw' (hps p hp)
      cases bp with
      | true =>
        obtain ⟨bc, ec, iffc⟩ := satisfies_correct hwf hw' hc
        refine ⟨bc, by simp [ep, ec, bind, Except.bind], ?_⟩
        rw [iffc]
        exact ⟨fun hc' _ => hc', fun himp => himp (iffp.mp rfl)⟩
      | false =>
        refine ⟨true, by simp [ep, bind, Except.bind, pure, Except.pure], ?_⟩
        exact ⟨fun _ hall => absurd (iffp.mpr hall) (by simp), fun _ => rfl⟩
  have hbt : b = true := hP.mpr fun w _ => hsound w
  unfold entails
  rw [hb, hbt]

end GamenProofs
