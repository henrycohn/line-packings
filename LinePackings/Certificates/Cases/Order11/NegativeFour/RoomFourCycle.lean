module

public import LinePackings.Certificates.Cases.Order11.RoomFourCycle
public import LinePackings.Certificates.Map.Neg4Sound

/-! # Negative four-cycles for the RoomFourCycle certificates

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk

private theorem neg4_roomc11Batch0 : ∀ i ∈ RoomFourCycleRows11.rows0, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [16434127904, 29839157334, 27038664301]) (by decide +kernel)

private theorem neg4_roomc11Batch1 : ∀ i ∈ RoomFourCycleRows11.rows1, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [29826310742, 9696986114]) (by decide +kernel)

theorem neg4_roomc11 : ∀ i ∈ roomcIdx11, NegCycle4 (entry tab11 i) :=
  (forall_append neg4_roomc11Batch0
    neg4_roomc11Batch1)

end LinePackings.Certificates.Map
