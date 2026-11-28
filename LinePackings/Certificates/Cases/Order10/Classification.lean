module

public import LinePackings.Certificates.Cases.Order10.Coverage
public import LinePackings.Certificates.Cases.Order10.LocalAngles

/-! # The possible certificate conclusions for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings

inductive Resolution10 (i : Nat) : Prop where
  | perim (listed : i ∈ perimIdx10) (cert : Perimeter 10 (entry tab10 i))
  | iso (listed : i ∈ isoIdx10) (cert : IsoFace 10 (entry tab10 i))
  | stress (listed : i ∈ stressIdx10) (cert : PosStress (entry tab10 i))
  | orient (listed : i ∈ orientIdx10) (cert : Conflict true (entry tab10 i))
  | support (listed : i ∈ supportIdx10) (cert : Support (entry tab10 i))
  | angleLocal (listed : i ∈ angleLocalIdx10) (cert : LocallyInfeasible par10 (entry tab10 i))
  | gram (listed : i ∈ gramIdx10) (cert : GramInfeasible gpar10 (entry tab10 i))
  | gramv (listed : i ∈ gramvIdx10) (cert : GramVecInfeasible gpar10 (entry tab10 i))
  | gramo (listed : i ∈ gramoIdx10) (cert : GramOrientInfeasible gpar10 (entry tab10 i))
  | room (listed : i ∈ roomIdx10) (missing : nv (entry tab10 i) < 10) (cert : GramNoRoom gpar10 (entry tab10 i))
  | noplace (listed : i ∈ noplaceIdx10) (cert : GramNoPlace gpar10 10 (entry tab10 i))
  | gramp (listed : i ∈ grampIdx10) (cert : GramOrientInfeasible gpar10 (entry tab10 i))
  | near10 (listed : i ∈ near10Idx10) (cert : GramNear gpar10 (entry tab10 i) nd10.n (frameCoords (core10Frame)) (1 / (nd10.E : ℝ)))
  | motion (listed : i ∈ motionIdx10) (cert : GramMotion gpar10 (entry tab10 i))
  | subgraph (hit : LinePackings.DirectSubgraphs.covered LinePackings.DirectSubgraphs.Order10.batches i = true)
  | faceCase (hit : ∃ row, LinePackings.DirectSubgraphs.Order10Faces.find? i = some row)

/-- Every in-range map has a checked conclusion. -/
theorem classify10 (i : Nat) (hi : i < ntab10) : Resolution10 i := by
  obtain ⟨ls, hls, hm⟩ := (cover10.1 i).mp hi
  simp only [lists10, List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h] at hm
  · exact .perim hm (perim10 i hm)
  · exact .iso hm (iso10 i hm)
  · exact .stress hm (stress10 i hm)
  · exact .orient hm (orient10 i hm)
  · exact .support hm (support10 i hm)
  · have hl : i ∈ angleLocalIdx10 := angleLocal_all10.symm ▸ hm
    exact .angleLocal hl (angleLocal10 i hl)
  · exact .gram hm (gram10 i hm)
  · exact .gramv hm (gramv10 i hm)
  · exact .gramo hm (gramo10 i hm)
  · exact .room hm (room10_missing i hm) (room10 i hm)
  · exact .noplace hm (noplace10 i hm)
  · exact .gramp hm (gramp10 i hm)
  · exact .near10 hm (near10_10 i hm)
  · exact .motion hm (motion10 i hm)
  · exact .subgraph ((List.mem_filter.mp hm).2)
  · exact .faceCase (LinePackings.DirectSubgraphs.Order10Faces.mem_indices_iff.mp hm)

end LinePackings.Certificates.Map
