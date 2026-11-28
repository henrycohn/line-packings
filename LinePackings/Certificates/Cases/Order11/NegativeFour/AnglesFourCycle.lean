module

public import LinePackings.Certificates.Cases.Order11.AnglesFourCycle
public import LinePackings.Certificates.Map.Neg4Sound

/-! # Negative four-cycles for the AnglesFourCycle certificates

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk

private theorem neg4_anglec11Batch0 : ∀ i ∈ anglecIdx11, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [16421530654, 9703290884, 30113897584, 33335647344, 23139521082, 9703290884, 16421530654, 16421530654, 16421530654, 16427823134, 23114612794, 23114612794, 6468943874, 16427823134]) (by decide +kernel)

theorem neg4_anglec11 : ∀ i ∈ anglecIdx11, NegCycle4 (entry tab11 i) :=
  neg4_anglec11Batch0

end LinePackings.Certificates.Map
