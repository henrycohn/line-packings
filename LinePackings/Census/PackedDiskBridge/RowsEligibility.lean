module

public import LinePackings.Census.PackedDiskBridge.RowsUpdate
public import LinePackings.Census.PackedDiskBridge.RowsIncidence
public import LinePackings.Census.SealedCornerPruning

/-! # A geometric prefix passes the packed corner and degree rules

The final weight controls all partial weights by the maximum contribution of a future
corner. At a sealed vertex the stored weight is already final, since a vertex off all
remaining region boundaries can never occur in a later face.
-/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

/-- The packed face guard on the actual raw counts. The terminal weight inequality is
only used when corner weighting is enabled. -/
theorem fitsFace_of_completion {N k cap : Nat} {s leaf : RawState} (weighted : Bool) (seen : Nat)
    (bounds : PrefixBounds N k s) (last : PrefixBounds N k leaf)
    (reaches : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨N,5,cap⟩ k)) s leaf)
    (allocated : ∀ i < 12, seen.testBit i → i < s.nextVertex-k)
    (heavy : weighted → ∀ i < leaf.nextVertex-k, 10 < cornerWeight k leaf i) :
    FitsFace 5 (s.nextVertex-k) weighted seen (vertexWord s.edges (faceData k s)) := by
  have fields (i : Nat) (hi : i < 12) := vertexWord_faceData_fields k s ⟨i,hi⟩
    (fun j => Nat.lt_of_le_of_lt (bounds.degree_le j) (by decide))
    (fun j => Nat.lt_of_le_of_lt (bounds.corners_le j) (by decide))
  obtain ⟨⟨suffix,hsuffix⟩,hfresh⟩ := faces_suffix_and_nextVertex_le reaches
  constructor
  · intro i hi _
    rw [(fields i hi).2.1]
    exact bounds.corners_le i
  · intro i hi onFace useWeights
    have used := allocated i hi onFace
    rw [(fields i hi).2.1,(fields i hi).2.2]
    exact ten_lt_cornerWeight_budget hsuffix (last.corners_le i) (heavy useWeights i (by omega))
  · intro i hi used closed
    rw [(fields i hi).1,(fields i hi).2.1] at closed
    rw [(fields i hi).1]
    exact bounds.sealed_degree i used closed.symm
  · intro i hi used closed useWeights
    rw [(fields i hi).1,(fields i hi).2.1] at closed
    have off := off_frontier_of_corners_eq_degree (bounds.incidence i) closed.symm
    have hcl : ClosedVertex k s i := ⟨used,fun f hf a ha e => off
      (List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨a,ha,e⟩⟩)⟩
    obtain ⟨endClosed,weight_eq⟩ := closedVertex_path hcl reaches
    rw [(fields i hi).2.2, ← weight_eq]
    exact heavy useWeights i endClosed.1

theorem PeelingTrace.remaining {N k cap : Nat} {leaf : RawState} (p : PeelingTrace N k cap leaf)
    (i : Fin (p.length+1)) :
    Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨N,5,cap⟩ k)) (p.state i) leaf := by
  apply Fin.reverseInduction (motive := fun j => Relation.ReflTransGen
    (FiniteSearch.Step terminal (children ⟨N,5,cap⟩ k)) (p.state j) leaf) _ _ i
  · simp only [p.last, Relation.ReflTransGen.refl]
  · exact fun j rest => (Relation.ReflTransGen.single (p.step j)).trans rest

/-- Every actual prefix satisfies the packed rules for any mask of allocated vertices,
once the terminal geometric weight inequality has been supplied. -/
theorem PeelingTrace.fitsFace {N k cap : Nat} {leaf : RawState} (trace : PeelingTrace N k cap leaf)
    (t : Fin (trace.length+1)) (weighted : Bool) (seen : Nat)
    (active : ∀ i < 12, seen.testBit i → i < (trace.state t).nextVertex-k)
    (heavy : weighted → ∀ i < leaf.nextVertex-k, 10 < cornerWeight k leaf i) :
    FitsFace 5 ((trace.state t).nextVertex-k) weighted seen
      (vertexWord (trace.state t).edges (faceData k (trace.state t))) := by
  have ending := trace.bounds (Fin.last trace.length)
  rw [trace.last] at ending
  exact fitsFace_of_completion weighted seen (trace.bounds t) ending (trace.remaining t) active heavy

end LinePackings.Census.PackedDiskBridge
