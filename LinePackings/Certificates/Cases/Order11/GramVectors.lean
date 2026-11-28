module

public import LinePackings.Certificates.Map.GramVecSound
public import LinePackings.Certificates.Cases.Order11.GramVectorsBatch0

/-! # Checked GramVectors certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

def gramvIdx11 : List Nat :=
  (((GramVectorsBatch0.idx0 ++ GramVectorsBatch0.idx1) ++ (GramVectorsBatch0.idx2 ++ (GramVectorsBatch0.idx3 ++ GramVectorsBatch0.idx4))) ++ ((GramVectorsBatch0.idx5 ++ (GramVectorsBatch0.idx6 ++ GramVectorsBatch0.idx7)) ++ (GramVectorsBatch0.idx8 ++ (GramVectorsBatch0.idx9 ++ GramVectorsBatch0.idx10))))

theorem gramv11 : ∀ i ∈ gramvIdx11, GramVecInfeasible gpar11 (entry tab11 i) :=
  (forall_append (forall_append (forall_append (gramVChunk_sound GramVectorsBatch0.ok0)
    (gramVChunk_sound GramVectorsBatch0.ok1))
    (forall_append (gramVChunk_sound GramVectorsBatch0.ok2)
    (forall_append (gramVChunk_sound GramVectorsBatch0.ok3)
    (gramVChunk_sound GramVectorsBatch0.ok4))))
    (forall_append (forall_append (gramVChunk_sound GramVectorsBatch0.ok5)
    (forall_append (gramVChunk_sound GramVectorsBatch0.ok6)
    (gramVChunk_sound GramVectorsBatch0.ok7)))
    (forall_append (gramVChunk_sound GramVectorsBatch0.ok8)
    (forall_append (gramVChunk_sound GramVectorsBatch0.ok9)
    (gramVChunk_sound GramVectorsBatch0.ok10)))))

end LinePackings.Certificates.Map
