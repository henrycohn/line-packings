module

public import LinePackings.Certificates.Cases.Order11.Coverage
public import LinePackings.Certificates.Cases.Order11.LocalAngles
public import LinePackings.Certificates.Cases.Order11.NegativeFour.AnglesFourCycle
public import LinePackings.Certificates.Cases.Order11.LocalAnglesFourCycle
public import LinePackings.Certificates.Cases.Order11.NegativeFour.GramFourCycle
public import LinePackings.Certificates.Cases.Order11.NegativeFour.GramVectorsFourCycle
public import LinePackings.Certificates.Cases.Order11.NegativeFour.GramOrientFourCycle
public import LinePackings.Certificates.Cases.Order11.NegativeFour.RoomFourCycle
public import LinePackings.Certificates.Cases.Order11.NegativeFour.NoPlaceFourCycle
public import LinePackings.Certificates.Cases.Order11.NegativeFour.GramPairFourCycle
public import LinePackings.Certificates.Terminal.Eleven

/-! # The possible certificate conclusions for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings

inductive Resolution11 (i : Nat) : Prop where
  | perim (listed : i ∈ perimIdx11) (cert : Perimeter 11 (entry tab11 i))
  | iso (listed : i ∈ isoIdx11) (cert : IsoFace 11 (entry tab11 i))
  | stress (listed : i ∈ stressIdx11) (cert : PosStress (entry tab11 i))
  | orient (listed : i ∈ orientIdx11) (cert : Conflict true (entry tab11 i))
  | support (listed : i ∈ supportIdx11) (cert : Support (entry tab11 i))
  | angleLocal (listed : i ∈ angleLocalIdx11) (cert : LocallyInfeasible par11 (entry tab11 i))
  | anglecLocal (listed : i ∈ anglecLocalIdx11) (cycle : NegCycle4 (entry tab11 i)) (cert : LocallyInfeasible par11c (entry tab11 i))
  | gram (listed : i ∈ gramIdx11) (cert : GramInfeasible gpar11 (entry tab11 i))
  | gramc (listed : i ∈ gramcIdx11) (cycle : NegCycle4 (entry tab11 i)) (cert : GramInfeasible gpar11c (entry tab11 i))
  | gramv (listed : i ∈ gramvIdx11) (cert : GramVecInfeasible gpar11 (entry tab11 i))
  | gramvc (listed : i ∈ gramvcIdx11) (cycle : NegCycle4 (entry tab11 i)) (cert : GramVecInfeasible gpar11c (entry tab11 i))
  | gramo (listed : i ∈ gramoIdx11) (cert : GramOrientInfeasible gpar11 (entry tab11 i))
  | gramoc (listed : i ∈ gramocIdx11) (cycle : NegCycle4 (entry tab11 i)) (cert : GramOrientInfeasible gpar11c (entry tab11 i))
  | roomc (listed : i ∈ roomcIdx11) (missing : nv (entry tab11 i) < 11) (cycle : NegCycle4 (entry tab11 i)) (cert : GramNoRoom gpar11c (entry tab11 i))
  | noplacec (listed : i ∈ noplacecIdx11) (cycle : NegCycle4 (entry tab11 i)) (cert : GramNoPlace gpar11c 11 (entry tab11 i))
  | grampc (listed : i ∈ grampcIdx11) (cycle : NegCycle4 (entry tab11 i)) (cert : GramOrientInfeasible gpar11c (entry tab11 i))
  | subgraph (hit : LinePackings.DirectSubgraphs.covered LinePackings.DirectSubgraphs.Order11.batches i = true)
  | terminal (h : (entry tab11 i) = LinePackings.Certificates.Terminal.Eleven.row)

/-- Every in-range map has a checked conclusion. -/
theorem classify11 (i : Nat) (hi : i < ntab11) : Resolution11 i := by
  obtain ⟨ls, hls, hm⟩ := (cover11.1 i).mp hi
  simp only [lists11, List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h] at hm
  · exact .perim hm (perim11 i hm)
  · exact .iso hm (iso11 i hm)
  · exact .stress hm (stress11 i hm)
  · exact .orient hm (orient11 i hm)
  · exact .support hm (support11 i hm)
  · have hl : i ∈ angleLocalIdx11 := angleLocal_all11.symm ▸ hm
    exact .angleLocal hl (angleLocal11 i hl)
  · have hl : i ∈ anglecLocalIdx11 := anglecLocal_all11.symm ▸ hm
    exact .anglecLocal hl (neg4_anglec11 i hm) (anglecLocal11 i hl)
  · exact .gram hm (gram11 i hm)
  · exact .gramc hm (neg4_gramc11 i hm) (gramc11 i hm)
  · exact .gramv hm (gramv11 i hm)
  · exact .gramvc hm (neg4_gramvc11 i hm) (gramvc11 i hm)
  · exact .gramo hm (gramo11 i hm)
  · exact .gramoc hm (neg4_gramoc11 i hm) (gramoc11 i hm)
  · exact .roomc hm (roomc11_missing i hm) (neg4_roomc11 i hm) (roomc11 i hm)
  · exact .noplacec hm (neg4_noplacec11 i hm) (noplacec11 i hm)
  · exact .grampc hm (neg4_grampc11 i hm) (grampc11 i hm)
  · exact .subgraph ((LinePackings.DirectSubgraphs.Order11.mem_indices_iff.mp hm).2)
  · have ht : i = LinePackings.Certificates.Terminal.Eleven.index := List.mem_singleton.mp hm
    exact .terminal (ht ▸ LinePackings.Certificates.Terminal.Eleven.entry_eq)

end LinePackings.Certificates.Map
