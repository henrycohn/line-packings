module

public import LinePackings.Certificates.Cases.Order11.NoPlaceFourCycle
public import LinePackings.Certificates.Map.Neg4Sound

/-! # Negative four-cycles for the NoPlaceFourCycle certificates

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk

private theorem neg4_noplacec11Batch0 : ∀ i ∈ NoPlaceFourCycleRows11.rows0, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [9703290884]) (by decide +kernel)

private theorem neg4_noplacec11Batch1 : ∀ i ∈ NoPlaceFourCycleRows11.rows1, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [13206073374]) (by decide +kernel)

theorem neg4_noplacec11 : ∀ i ∈ noplacecIdx11, NegCycle4 (entry tab11 i) :=
  (forall_append neg4_noplacec11Batch0
    neg4_noplacec11Batch1)

end LinePackings.Certificates.Map
