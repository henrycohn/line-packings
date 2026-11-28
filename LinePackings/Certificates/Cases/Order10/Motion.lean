module

public import LinePackings.Certificates.Map.GramMotionSound
public import LinePackings.Certificates.Cases.Order10.MotionBatch0

/-! # Checked Motion certificates for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order10 LinePackings

def motionIdx10 : List Nat :=
  MotionBatch0.idx0

theorem motion10 : ∀ i ∈ motionIdx10, GramMotion gpar10 (entry tab10 i) :=
  (gramMChunk_sound MotionBatch0.ok0)

end LinePackings.Certificates.Map
