module

public import LinePackings.Certificates.Map.GramSound
public import LinePackings.Certificates.Cases.Order8.GramBatch0

/-! # Checked Gram certificates for 8 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order8 LinePackings

def gramIdx8 : List Nat :=
  (GramBatch0.idx0 ++ (GramBatch0.idx1 ++ GramBatch0.idx2))

theorem gram8 : ∀ i ∈ gramIdx8, GramInfeasible gpar8 (entry tab8 i) :=
  (forall_append (gramChunk_sound GramBatch0.ok0)
    (forall_append (gramChunk_sound GramBatch0.ok1)
    (gramChunk_sound GramBatch0.ok2)))

end LinePackings.Certificates.Map
