module

public import LinePackings.Certificates.Map.OrientSound
public import LinePackings.Certificates.Cases.Order12.OrientationBatch0

/-! # Checked Orientation certificates for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order12 LinePackings

def orientIdx12 : List Nat :=
  (((OrientationBatch0.idx0 ++ OrientationBatch0.idx1) ++ (OrientationBatch0.idx2 ++ OrientationBatch0.idx3)) ++ ((OrientationBatch0.idx4 ++ OrientationBatch0.idx5) ++ (OrientationBatch0.idx6 ++ (OrientationBatch0.idx7 ++ OrientationBatch0.idx8))))

theorem orient12 : ∀ i ∈ orientIdx12, Conflict false (entry tab12 i) :=
  (forall_append (forall_append (forall_append (orientChunk_sound OrientationBatch0.ok0)
    (orientChunk_sound OrientationBatch0.ok1))
    (forall_append (orientChunk_sound OrientationBatch0.ok2)
    (orientChunk_sound OrientationBatch0.ok3)))
    (forall_append (forall_append (orientChunk_sound OrientationBatch0.ok4)
    (orientChunk_sound OrientationBatch0.ok5))
    (forall_append (orientChunk_sound OrientationBatch0.ok6)
    (forall_append (orientChunk_sound OrientationBatch0.ok7)
    (orientChunk_sound OrientationBatch0.ok8)))))

end LinePackings.Certificates.Map
