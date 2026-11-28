module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Cases.Order10.IsolatedBatch0

/-! # Checked Isolated certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

def isoIdx10 : List Nat :=
  (((IsolatedBatch0.idx0 ++ (IsolatedBatch0.idx1 ++ IsolatedBatch0.idx2)) ++ (IsolatedBatch0.idx3 ++ (IsolatedBatch0.idx4 ++ IsolatedBatch0.idx5))) ++ ((IsolatedBatch0.idx6 ++ (IsolatedBatch0.idx7 ++ IsolatedBatch0.idx8)) ++ ((IsolatedBatch0.idx9 ++ IsolatedBatch0.idx10) ++ (IsolatedBatch0.idx11 ++ IsolatedBatch0.idx12))))

theorem iso10 : ∀ i ∈ isoIdx10, IsoFace 10 (entry tab10 i) :=
  (forall_append (forall_append (forall_append (isoChunk_sound IsolatedBatch0.ok0)
    (forall_append (isoChunk_sound IsolatedBatch0.ok1)
    (isoChunk_sound IsolatedBatch0.ok2)))
    (forall_append (isoChunk_sound IsolatedBatch0.ok3)
    (forall_append (isoChunk_sound IsolatedBatch0.ok4)
    (isoChunk_sound IsolatedBatch0.ok5))))
    (forall_append (forall_append (isoChunk_sound IsolatedBatch0.ok6)
    (forall_append (isoChunk_sound IsolatedBatch0.ok7)
    (isoChunk_sound IsolatedBatch0.ok8)))
    (forall_append (forall_append (isoChunk_sound IsolatedBatch0.ok9)
    (isoChunk_sound IsolatedBatch0.ok10))
    (forall_append (isoChunk_sound IsolatedBatch0.ok11)
    (isoChunk_sound IsolatedBatch0.ok12)))))

end LinePackings.Certificates.Map
