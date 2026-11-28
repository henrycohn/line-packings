module

public import LinePackings.Certificates.Cases.Order12.Coverage
public import LinePackings.Certificates.Cases.Order12.LocalAngles
public import LinePackings.Certificates.Terminal.Twelve

/-! # The possible certificate conclusions for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings

inductive Resolution12 (i : Nat) : Prop where
  | iso (listed : i ∈ isoIdx12) (cert : IsoFace 12 (entry tab12 i))
  | stress (listed : i ∈ stressIdx12) (cert : PosStress (entry tab12 i))
  | orient (listed : i ∈ orientIdx12) (cert : Conflict false (entry tab12 i))
  | support (listed : i ∈ supportIdx12) (cert : Support (entry tab12 i))
  | angleLocal (listed : i ∈ angleLocalIdx12) (cert : LocallyInfeasible par12 (entry tab12 i))
  | gram (listed : i ∈ gramIdx12) (cert : GramInfeasible gpar12 (entry tab12 i))
  | gramv (listed : i ∈ gramvIdx12) (cert : GramVecInfeasible gpar12 (entry tab12 i))
  | gramo (listed : i ∈ gramoIdx12) (cert : GramOrientInfeasible gpar12 (entry tab12 i))
  | gramp (listed : i ∈ grampIdx12) (cert : GramOrientInfeasible gpar12 (entry tab12 i))
  | near12 (listed : i ∈ near12Idx12) (cert : GramNear gpar12 (entry tab12 i) nd12.n (frameCoords (LinePackings.Certificates.twelveFrame)) (1 / (nd12.E : ℝ)))
  | subgraph (hit : LinePackings.DirectSubgraphs.covered LinePackings.DirectSubgraphs.Order12.batches i = true)
  | faceCase (hit : ∃ row, LinePackings.DirectSubgraphs.Order12Faces.find? i = some row)
  | terminal (h : (entry tab12 i) = LinePackings.Certificates.Terminal.Twelve.row)

/-- Every in-range map has a checked conclusion. -/
theorem classify12 (i : Nat) (hi : i < ntab12) : Resolution12 i := by
  obtain ⟨ls, hls, hm⟩ := (cover12.1 i).mp hi
  simp only [lists12, List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h] at hm
  · exact .iso hm (iso12 i hm)
  · exact .stress hm (stress12 i hm)
  · exact .orient hm (orient12 i hm)
  · exact .support hm (support12 i hm)
  · have hl : i ∈ angleLocalIdx12 := angleLocal_all12.symm ▸ hm
    exact .angleLocal hl (angleLocal12 i hl)
  · exact .gram hm (gram12 i hm)
  · exact .gramv hm (gramv12 i hm)
  · exact .gramo hm (gramo12 i hm)
  · exact .gramp hm (gramp12 i hm)
  · exact .near12 hm (near12_12 i hm)
  · exact .subgraph ((LinePackings.DirectSubgraphs.Order12.mem_indices_iff.mp hm).2)
  · exact .faceCase (LinePackings.DirectSubgraphs.Order12Faces.mem_indices_iff.mp hm)
  · have ht : i = LinePackings.Certificates.Terminal.Twelve.index := List.mem_singleton.mp hm
    exact .terminal (ht ▸ LinePackings.Certificates.Terminal.Twelve.entry_eq)

end LinePackings.Certificates.Map
