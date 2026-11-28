module

public import LinePackings.Certificates.Map.GramVecSound
public import LinePackings.Certificates.Cases.Order11.GramOrientBatch0

/-! # Checked GramOrient certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

def gramoIdx11 : List Nat :=
  (GramOrientBatch0.idx0 ++ (GramOrientBatch0.idx1 ++ GramOrientBatch0.idx2))

theorem gramo11 : ∀ i ∈ gramoIdx11, GramOrientInfeasible gpar11 (entry tab11 i) :=
  (forall_append (gramOChunk_sound GramOrientBatch0.ok0)
    (forall_append (gramOChunk_sound GramOrientBatch0.ok1)
    (gramOChunk_sound GramOrientBatch0.ok2)))

end LinePackings.Certificates.Map
