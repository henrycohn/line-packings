module

public import LinePackings.Certificates.Cases.Order11.GramPairFourCycle
public import LinePackings.Certificates.Map.Neg4Sound

/-! # Negative four-cycles for the GramPairFourCycle certificates

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk

private theorem neg4_grampc11Batch0 : ∀ i ∈ GramPairFourCycleRows11.rows0, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [30101050992, 23152367674, 6468943874, 6468943874]) (by decide +kernel)

private theorem neg4_grampc11Batch1 : ∀ i ∈ GramPairFourCycleRows11.rows1, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [16427823134, 16427823134, 16427823134, 16434115614]) (by decide +kernel)

private theorem neg4_grampc11Batch2 : ∀ i ∈ GramPairFourCycleRows11.rows2, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [29826310742]) (by decide +kernel)

private theorem neg4_grampc11Batch3 : ∀ i ∈ GramPairFourCycleRows11.rows3, NegCycle4 (entry tab11 i) :=
  neg4Chunk_sound (hs := [6468943874]) (by decide +kernel)

theorem neg4_grampc11 : ∀ i ∈ grampcIdx11, NegCycle4 (entry tab11 i) :=
  (forall_append (forall_append neg4_grampc11Batch0
    neg4_grampc11Batch1)
    (forall_append neg4_grampc11Batch2
    neg4_grampc11Batch3))

end LinePackings.Certificates.Map
