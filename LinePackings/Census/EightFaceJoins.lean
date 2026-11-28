module

public import LinePackings.Census.CatalogueRotation
public import LinePackings.Census.DirectedBoundaryEdges

/-! # Checked propagation across adjacent lifted face words -/

@[expose] public section

namespace LinePackings.Census

/-- Two different lifted face boundaries sharing an oppositely directed
edge. A separating label certifies that their vertex sets differ. -/
structure RotationFaceJoin (N : ℕ) where
  parent : ℕ
  child : ℕ
  start : Fin (2*N)
  stop : Fin (2*N)
  separator : Fin (2*N)

variable {N : ℕ}

def RotationFaceJoin.Valid (j : RotationFaceJoin N) (a b : List (Fin (2*N))) : Prop :=
  (j.start,j.stop) ∈ directedBoundaryEdges a ∧
  (j.stop,j.start) ∈ directedBoundaryEdges b ∧
  ((j.separator ∈ a ∧ j.separator ∉ b) ∨ (j.separator ∈ b ∧ j.separator ∉ a))

instance (j : RotationFaceJoin N) (a b : List (Fin (2*N))) : Decidable (j.Valid a b) := by
  unfold RotationFaceJoin.Valid
  infer_instance

def checkRotationJoins (faces : List (List (Fin (2*N)))) : List (RotationFaceJoin N) → List (List (Fin (2*N))) → Bool
  | [],seen => faces.all (fun word => seen.contains word)
  | j :: js,seen =>
    match faces[j.parent]?,faces[j.child]? with
    | some a,some b => if a ∈ seen ∧ j.Valid a b then checkRotationJoins faces js (b :: seen) else false
    | _,_ => false

def CatalogueRotation.checkFaceConnectivity (entry : CatalogueRotation N) (joins : List (RotationFaceJoin N)) : Bool :=
  match entry.faces.head? with
  | none => false
  | some root => checkRotationJoins entry.faces joins [root]

private theorem forall_of_checkRotationJoins {faces : List (List (Fin (2*N)))} {joins : List (RotationFaceJoin N)}
    {seen : List (List (Fin (2*N)))} {Q : List (Fin (2*N)) → Prop}
    (hprop : ∀ (j : RotationFaceJoin N) a b, a ∈ faces → b ∈ faces → j.Valid a b → Q a → Q b)
    (hseen : ∀ a ∈ seen, Q a) (hcheck : checkRotationJoins faces joins seen = true) :
    ∀ a ∈ faces, Q a := by
  induction joins generalizing seen with
  | nil =>
    intro a ha
    exact hseen a (List.contains_iff_mem.mp (List.all_eq_true.mp hcheck a ha))
  | cons j js ih =>
    simp only [checkRotationJoins] at hcheck
    split at hcheck
    · rename_i a b hpa hch
      split at hcheck
      · rename_i hv
        refine ih ?_ hcheck
        intro z hz
        rcases List.mem_cons.mp hz with he | hz
        · exact he.symm ▸ hprop j a b (List.mem_of_getElem? hpa) (List.mem_of_getElem? hch) hv.2 (hseen a hv.1)
        · exact hseen z hz
      · contradiction
    · contradiction

theorem CatalogueRotation.forall_face_of_checkFaceConnectivity {entry : CatalogueRotation N}
    {joins : List (RotationFaceJoin N)} (hcheck : entry.checkFaceConnectivity joins = true) :
    ∃ root ∈ entry.faces, ∀ {Q : List (Fin (2*N)) → Prop}, Q root →
      (∀ (j : RotationFaceJoin N) a b, a ∈ entry.faces → b ∈ entry.faces → j.Valid a b → Q a → Q b) →
      ∀ a ∈ entry.faces, Q a := by
  unfold CatalogueRotation.checkFaceConnectivity at hcheck
  split at hcheck
  · contradiction
  · rename_i root hroot
    refine ⟨root,List.mem_of_head? hroot,fun hQ hprop => forall_of_checkRotationJoins hprop ?_ hcheck⟩
    intro a ha
    exact (List.mem_singleton.mp ha).symm ▸ hQ

abbrev FaceJoin := RotationFaceJoin 8
abbrev FaceJoin.Valid := @RotationFaceJoin.Valid 8
abbrev checkFaceJoins := @checkRotationJoins 8

def EightCatalogueCase.checkFaceConnectivity (e : EightCatalogueCase) (js : List FaceJoin) : Bool :=
  e.rotation.checkFaceConnectivity js

theorem EightCatalogueCase.forall_face_of_checkFaceConnectivity {e : EightCatalogueCase} {js : List FaceJoin}
    (h : e.checkFaceConnectivity js = true) :
    type_of% (CatalogueRotation.forall_face_of_checkFaceConnectivity (entry := e.rotation) h) :=
  CatalogueRotation.forall_face_of_checkFaceConnectivity h

end LinePackings.Census
