module

public import LinePackings.Census.RawNameDecoding
import Mathlib.Data.List.Perm.Basic

/-! # The literal two disk copies used by from_faces

Each source face is decoded, followed by its reversed antipodal copy.
This is the finite data transformation before the successor assertions.
-/

public section

namespace LinePackings.Census

@[expose] def gluedFaceWords (cycle : ℕ) (faces : List (List ℕ)) : List (List (ℕ × Bool)) :=
  faces.flatMap (fun word =>
    let lifted := word.map (fun j => (quotient cycle j,sheet cycle j))
    [lifted,lifted.reverse.map (fun v => (v.1,!v.2))])

theorem mem_gluedFaceWords_iff (cycle : ℕ) (faces : List (List ℕ)) (word : List (ℕ × Bool)) :
    word ∈ gluedFaceWords cycle faces ↔ ∃ face ∈ faces,
      word = face.map (fun j => (quotient cycle j,sheet cycle j)) ∨
        word = (face.map (fun j => (quotient cycle j,sheet cycle j))).reverse.map (fun v => (v.1,!v.2)) := by
  simp only [gluedFaceWords,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]

private theorem doubled_directed_edges_perm {α : Type*} (words : List (List α)) (A : α → α) :
    ((words.flatMap (fun word => [word,word.reverse.map A])).flatMap directedBoundaryEdges).Perm
      (words.flatMap directedBoundaryEdges++
        (words.flatMap directedBoundaryEdges).map (fun p => (A p.2,A p.1))) := by
  induction words with
  | nil => exact List.Perm.refl _
  | cons word words ih =>
    have hAnti : (directedBoundaryEdges (word.reverse.map A)).Perm
        ((directedBoundaryEdges word).map (fun p => (A p.2,A p.1))) := by
      rw [directedBoundaryEdges_map]
      have h := (directedBoundaryEdges_reverse_perm word).map (fun p => (A p.1,A p.2))
      simpa only [List.map_map,Function.comp_def,Prod.swap] using h
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append,List.map_append]
    have hFirst := (List.Perm.append (List.Perm.refl (directedBoundaryEdges word)) hAnti).append ih
    have hComm : (((directedBoundaryEdges word).map (fun p => (A p.2,A p.1)))++
        words.flatMap directedBoundaryEdges).Perm
        (words.flatMap directedBoundaryEdges++((directedBoundaryEdges word).map (fun p => (A p.2,A p.1)))) :=
      List.perm_append_comm
    have hSwap := hComm.append_right
        ((words.flatMap directedBoundaryEdges).map (fun p => (A p.2,A p.1)))
    have hSwap' := hSwap.append_left (directedBoundaryEdges word)
    exact hFirst.trans (by simpa only [List.append_assoc] using hSwap')

theorem gluedFaceWords_directed_edges_perm (cycle : ℕ) (faces : List (List ℕ)) :
    let normal := (faces.map (fun word => word.map (fun j => (quotient cycle j,sheet cycle j)))).flatMap directedBoundaryEdges
    ((gluedFaceWords cycle faces).flatMap directedBoundaryEdges).Perm
      (normal++normal.map (fun p => ((p.2.1,!p.2.2),(p.1.1,!p.1.2)))) := by
  have h := doubled_directed_edges_perm
    (faces.map (fun word => word.map (fun j => (quotient cycle j,sheet cycle j))))
    (fun v : ℕ × Bool => (v.1,!v.2))
  simpa only [gluedFaceWords,List.flatMap_map,Function.comp_def] using h

end LinePackings.Census
