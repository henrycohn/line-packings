module

public import LinePackings.Certificates.Map.GramVecSound
public import LinePackings.Certificates.Cases.Order8.GramVectorsBatch0

/-! # Checked GramVectors certificates for 8 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order8 LinePackings

def gramvIdx8 : List Nat :=
  (GramVectorsBatch0.idx0 ++ GramVectorsBatch0.idx1)

theorem gramv8 : ∀ i ∈ gramvIdx8, GramVecInfeasible gpar8 (entry tab8 i) :=
  (forall_append (gramVChunk_sound GramVectorsBatch0.ok0)
    (gramVChunk_sound GramVectorsBatch0.ok1))

end LinePackings.Certificates.Map
