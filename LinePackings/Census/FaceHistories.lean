module

public import LinePackings.Census.Peeling

/-! # Checking membership in the disk search by a supplied face history -/

@[expose] public section

namespace LinePackings.Census

def followFace (bounds : Bounds) (cycle : ℕ) (state : RawState) (face : List ℕ) :
    Option RawState := do
  if terminal state then none else
    let next ← children bounds cycle state
    next.find? (fun child => child.faces == state.faces ++ [face])

def followFaces (bounds : Bounds) (cycle : ℕ) :
    RawState → List (List ℕ) → Option RawState
  | state, [] => some state
  | state, face :: faces => do
    let next ← followFace bounds cycle state face
    followFaces bounds cycle next faces

theorem step_of_followFace {bounds : Bounds} {cycle : ℕ} {state next : RawState}
    {face : List ℕ} (h : followFace bounds cycle state face = some next) :
    FiniteSearch.Step terminal (children bounds cycle) state next := by
  unfold followFace at h
  cases hterminal : terminal state with
  | true => simp [hterminal] at h
  | false =>
    cases hchildren : children bounds cycle state with
    | none => simp [hterminal, hchildren] at h
    | some children =>
      simp only [hterminal, Bool.false_eq_true, ite_false, hchildren] at h
      change children.find? (fun child => child.faces == state.faces ++ [face]) = some next at h
      exact ⟨hterminal,children,hchildren,List.mem_of_find?_eq_some h⟩

theorem reachable_of_followFaces {bounds : Bounds} {cycle : ℕ} {state next : RawState}
    {faces : List (List ℕ)} (h : followFaces bounds cycle state faces = some next) :
    Relation.ReflTransGen (FiniteSearch.Step terminal (children bounds cycle)) state next := by
  induction faces generalizing state with
  | nil =>
    have heq : state = next := Option.some.inj h
    subst next
    exact Relation.ReflTransGen.refl
  | cons face faces ih =>
    cases hface : followFace bounds cycle state face with
    | none => simp [followFaces, hface] at h
    | some mid =>
      simp only [followFaces, hface] at h
      change followFaces bounds cycle mid faces = some next at h
      exact (Relation.ReflTransGen.single (step_of_followFace hface)).trans
        (ih h)

end LinePackings.Census
