module

public import LinePackings.Census.EightFaceJoins

/-! # Computing face joins from the owners of directed edges

Each lookup gives the face containing the reverse of a boundary edge. Its
endpoint pair and a vertex in the symmetric difference of the two faces
are witnesses for the connectivity checker.
-/

@[expose] public section
namespace LinePackings.Census

def CatalogueRotation.directedJoinTree {N : ℕ} (entry : CatalogueRotation N) : List (RotationFaceJoin N) :=
  let width := entry.faces.length.log2 + 1
  let field := (1 <<< width) - 1
  let key (u v : Fin (2*N)) := u.val * (2*N) + v.val
  let info := (entry.faces.map fun f =>
    (f.zip (f.drop 1 ++ f.take 1), f.foldl (fun m v => m ||| (1 <<< v.val)) (0:ℕ))).toArray
  let owner := info.toList.zipIdx.foldl (fun m (face,i) =>
    face.1.foldl (fun mask (u,v) => mask ||| ((i+1) <<< (width * key u v))) m) (0:ℕ)
  let rec grow : ℕ → List ℕ → ℕ → List (RotationFaceJoin N) → List (RotationFaceJoin N)
    | 0,_,_,joins => joins.reverse
    | _+1,[],_,joins => joins.reverse
    | fuel+1,p::queue,seen,joins =>
      match info[p]? with
      | none => joins.reverse
      | some (edges,vs) =>
        let (marked,newFaces,newJoins) := edges.foldl (fun state (u,v) =>
          let child := (owner >>> (width*key v u)) &&& field
          if child == 0 || state.1.testBit (child-1) then state else
            match info[child-1]? with
            | none => state
            | some (_,other) =>
              let difference := vs ^^^ other
              let witness := difference.log2
              if h : difference ≠ 0 ∧ witness < 2*N then
                (state.1 ||| (1 <<< (child-1)), (child-1)::state.2.1,
                  ⟨p,child-1,u,v,⟨witness,h.2⟩⟩ :: state.2.2)
              else state) (seen,[],joins)
        grow fuel (queue ++ newFaces.reverse) marked newJoins
  grow entry.faces.length [0] 1 []

end LinePackings.Census
