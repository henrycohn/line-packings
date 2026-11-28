module

public import LinePackings.Certificates.Map.GramSound
public import LinePackings.Certificates.Cases.Order11.GramBatch0

/-! # Checked Gram certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

def gramIdx11 : List Nat :=
  ((((GramBatch0.idx0 ++ GramBatch0.idx1) ++ (GramBatch0.idx2 ++ (GramBatch0.idx3 ++ GramBatch0.idx4))) ++ ((GramBatch0.idx5 ++ (GramBatch0.idx6 ++ GramBatch0.idx7)) ++ (GramBatch0.idx8 ++ (GramBatch0.idx9 ++ GramBatch0.idx10)))) ++ (((GramBatch0.idx11 ++ GramBatch0.idx12) ++ (GramBatch0.idx13 ++ (GramBatch0.idx14 ++ GramBatch0.idx15))) ++ ((GramBatch0.idx16 ++ (GramBatch0.idx17 ++ GramBatch0.idx18)) ++ (GramBatch0.idx19 ++ (GramBatch0.idx20 ++ GramBatch0.idx21)))))

theorem gram11 : ∀ i ∈ gramIdx11, GramInfeasible gpar11 (entry tab11 i) :=
  (forall_append (forall_append (forall_append (forall_append (gramChunk_sound GramBatch0.ok0)
    (gramChunk_sound GramBatch0.ok1))
    (forall_append (gramChunk_sound GramBatch0.ok2)
    (forall_append (gramChunk_sound GramBatch0.ok3)
    (gramChunk_sound GramBatch0.ok4))))
    (forall_append (forall_append (gramChunk_sound GramBatch0.ok5)
    (forall_append (gramChunk_sound GramBatch0.ok6)
    (gramChunk_sound GramBatch0.ok7)))
    (forall_append (gramChunk_sound GramBatch0.ok8)
    (forall_append (gramChunk_sound GramBatch0.ok9)
    (gramChunk_sound GramBatch0.ok10)))))
    (forall_append (forall_append (forall_append (gramChunk_sound GramBatch0.ok11)
    (gramChunk_sound GramBatch0.ok12))
    (forall_append (gramChunk_sound GramBatch0.ok13)
    (forall_append (gramChunk_sound GramBatch0.ok14)
    (gramChunk_sound GramBatch0.ok15))))
    (forall_append (forall_append (gramChunk_sound GramBatch0.ok16)
    (forall_append (gramChunk_sound GramBatch0.ok17)
    (gramChunk_sound GramBatch0.ok18)))
    (forall_append (gramChunk_sound GramBatch0.ok19)
    (forall_append (gramChunk_sound GramBatch0.ok20)
    (gramChunk_sound GramBatch0.ok21))))))

end LinePackings.Certificates.Map
