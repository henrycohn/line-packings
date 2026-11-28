module

public import LinePackings.Census.Peeling
import LinePackings.Census.ReplayFaceHistory
import LinePackings.Census.ChildrenTraces
import LinePackings.Census.PathBranches

/-! # The face-size bound of a disk search

A child appends exactly one face. The search at another face-size bound finds
the same child as soon as the bound allows that face. Consequently the stored
face words of the final state suffice to tighten the bound along its entire path.
-/

public section
namespace LinePackings.Census

private def Finishes (s t : RawState) (path : List ℕ) (fuel : ℕ)
    (run : ℕ → List RawState) : Prop :=
  ∃ word, t.faces = s.faces ++ [word] ∧
    3 ≤ word.length ∧ path.length ≤ word.length ∧ word.length ≤ path.length + fuel ∧
    ∀ k, word.length ≤ path.length + k → t ∈ run k

private theorem Finishes.of_extension {s next t : RawState} {path : List ℕ} {v fuel : ℕ}
    {run nextRun : ℕ → List RawState} (hs : next.faces = s.faces)
    (ih : Finishes next t (path ++ [v]) fuel nextRun)
    (step : ∀ k, t ∈ nextRun k → t ∈ run (k+1)) :
    Finishes s t path (fuel+1) run := by
  obtain ⟨word,hw,hmin,hlo,hhi,hk⟩ := ih
  simp only [List.length_append, List.length_singleton] at hlo hhi hk
  refine ⟨word, hs ▸ hw, hmin, by omega, by omega, ?_⟩
  intro k h
  cases k with
  | zero => omega
  | succ k => exact step k (hk k (by omega))

private theorem extendPath_faceCap (b : Bounds) (cap c : ℕ) (boundary : List ℕ)
    (rest : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ)) (fuel : ℕ)
    (s : RawState) (path : List ℕ) (pos : List (ℕ × ℕ)) (last old fresh : ℕ)
    (seen : List ℕ) {t : RawState}
    (hm : t ∈ extendPath b c boundary rest first pairs fuel s path pos last old fresh seen) :
    Finishes s t path fuel (fun k =>
      extendPath {b with face := cap} c boundary rest first pairs k s path pos last old fresh seen) := by
  have closed {s : RawState} {path : List ℕ} {pos : List (ℕ × ℕ)} {last old fresh : ℕ}
      {seen : List ℕ} {fuel : ℕ} (h : t ∈ (if 3 ≤ path.length then
        ((addEdge b c pairs s last first).bind fun m =>
          finishFace b c m boundary rest first path pos fresh).toList else [])) :
      Finishes s t path fuel (fun k =>
        extendPath {b with face := cap} c boundary rest first pairs k s path pos last old fresh seen) := by
    split at h
    next hlen =>
      obtain ⟨m,he,hf⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp h)
      refine ⟨path, ?_, hlen, Nat.le_refl _, Nat.le_add_right _ _, fun k _ => ?_⟩
      · rw [← addEdge_faces he]
        unfold finishFace at hf
        dsimp only at hf
        split at hf
        · exact congrArg RawState.faces (Option.some.inj hf).symm
        · contradiction
      · exact mem_extendPath_closed _ c boundary rest first pairs k s m t path pos last old fresh
          seen hlen he hf
    next => contradiction
  induction fuel generalizing s path pos last old fresh seen with
  | zero => exact closed (by simpa only [extendPath] using hm)
  | succ fuel ih =>
    rw [extendPath] at hm
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact closed h
      · obtain ⟨idx,hidx,h⟩ := List.mem_flatMap.mp h
        cases hv : boundary[idx]? with
        | none => simp only [hv,List.not_mem_nil] at h
        | some v =>
          simp only [hv] at h
          split at h
          next => contradiction
          next unseen =>
            obtain ⟨m,he,hm⟩ := List.mem_flatMap.mp h
            have hedge := Option.mem_toList.mp he
            refine Finishes.of_extension (addEdge_faces hedge) (ih _ _ _ _ _ _ _ hm) ?_
            intro k hk
            exact mem_extendPath_old_branch _ c boundary rest first pairs k s m t
              path pos last old fresh idx v seen hidx hv (Bool.eq_false_iff.mpr unseen) hedge hk
    · split at h
      next hbound =>
        obtain ⟨m,he,hm⟩ := List.mem_flatMap.mp h
        have hedge := Option.mem_toList.mp he
        refine Finishes.of_extension (addEdge_faces hedge) (ih _ _ _ _ _ _ _ hm) ?_
        intro k hk
        exact mem_extendPath_fresh_branch _ c boundary rest first pairs k s m t
          path pos last old fresh seen hbound hedge hk
      next => contradiction

private theorem step_faceCap {b : Bounds} {c cap : ℕ} {s t : RawState}
    (h : FiniteSearch.Step terminal (children b c) s t) :
    ∃ word, t.faces = s.faces ++ [word] ∧ word.length ≤ b.face ∧
      (word.length ≤ cap → FiniteSearch.Step terminal (children {b with face := cap} c) s t) := by
  obtain ⟨hne,next,hc,hm⟩ := h
  cases hr : s.regions with
  | nil => simp [terminal,hr] at hne
  | cons boundary rest =>
    rcases boundary with _ | ⟨a, _ | ⟨v, tail⟩⟩
    · simp [children,hr] at hc
    · simp [children,hr] at hc
    simp only [children,hr] at hc
    split at hc
    next => contradiction
    next hsize =>
      obtain rfl := Option.some.inj hc
      obtain ⟨word,hw,hmin,_,hhi,hk⟩ := extendPath_faceCap b cap c _ _ _ _ _ _ _ _ _ _ _ _ hm
      simp only [List.length_cons,List.length_nil] at hhi hk
      refine ⟨word, hw, by omega, ?_⟩
      intro hlen
      exact ⟨hne, _, children_eq_some_of_head _ _ _ _ _ _ _ hr (Nat.le_trans hmin hlen), hk (cap-2) (by omega)⟩

/-- A proved path remains valid at any new face bound containing all of its final faces. -/
theorem reachable_of_face_lengths {b : Bounds} {c cap : ℕ} {s t : RawState}
    (p : Relation.ReflTransGen (FiniteSearch.Step terminal (children b c)) s t)
    (hfaces : ∀ f ∈ t.faces, f.length ≤ cap) :
    Relation.ReflTransGen (FiniteSearch.Step terminal (children {b with face := cap} c)) s t := by
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨word,hw,_,hstep⟩ := step_faceCap (cap := cap) h
    rw [hw] at hfaces
    exact .tail (ih (fun f hf => hfaces f (List.mem_append_left _ hf)))
      (hstep (hfaces word (List.mem_append_right _ (List.mem_singleton_self _))))

/-- Every added face meets the original bound. This also covers arbitrary
prefixes whose stored faces already met the bound. -/
theorem face_lengths_of_reachable {b : Bounds} {c : ℕ} {s t : RawState}
    (p : Relation.ReflTransGen (FiniteSearch.Step terminal (children b c)) s t)
    (hfaces : ∀ f ∈ s.faces, f.length ≤ b.face) : ∀ f ∈ t.faces, f.length ≤ b.face := by
  induction p with
  | refl => exact hfaces
  | tail _ h ih =>
    obtain ⟨word,hw,hs,_⟩ := step_faceCap (cap := b.face) h
    intro f hf
    rw [hw] at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ih f hf
    · exact (List.mem_singleton.mp hf) ▸ hs

/-- Raising the face bound cannot remove a path, even from a prefilled root. -/
theorem reachable_mono_faceCap {b : Bounds} {c cap : ℕ} (hle : b.face ≤ cap) {s t : RawState}
    (p : Relation.ReflTransGen (FiniteSearch.Step terminal (children b c)) s t) :
    Relation.ReflTransGen (FiniteSearch.Step terminal (children {b with face := cap} c)) s t := by
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨_,_,hs,hstep⟩ := step_faceCap (cap := cap) h
    exact .tail ih (hstep (Nat.le_trans hs hle))

end LinePackings.Census
