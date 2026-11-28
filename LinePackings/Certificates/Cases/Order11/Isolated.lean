module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Cases.Order11.IsolatedBatch0

/-! # Checked Isolated certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

def isoIdx11 : List Nat :=
  ((IsolatedBatch0.idx0 ++ (IsolatedBatch0.idx1 ++ IsolatedBatch0.idx2)) ++ ((IsolatedBatch0.idx3 ++ IsolatedBatch0.idx4) ++ (IsolatedBatch0.idx5 ++ IsolatedBatch0.idx6)))

theorem iso11 : ∀ i ∈ isoIdx11, IsoFace 11 (entry tab11 i) :=
  (forall_append (forall_append (isoChunk_sound IsolatedBatch0.ok0)
    (forall_append (isoChunk_sound IsolatedBatch0.ok1)
    (isoChunk_sound IsolatedBatch0.ok2)))
    (forall_append (forall_append (isoChunk_sound IsolatedBatch0.ok3)
    (isoChunk_sound IsolatedBatch0.ok4))
    (forall_append (isoChunk_sound IsolatedBatch0.ok5)
    (isoChunk_sound IsolatedBatch0.ok6))))

end LinePackings.Certificates.Map
