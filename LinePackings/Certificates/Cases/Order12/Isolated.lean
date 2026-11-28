module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Cases.Order12.IsolatedBatch0

/-! # Checked Isolated certificates for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order12 LinePackings

def isoIdx12 : List Nat :=
  IsolatedBatch0.idx0

theorem iso12 : ∀ i ∈ isoIdx12, IsoFace 12 (entry tab12 i) :=
  (isoChunk_sound IsolatedBatch0.ok0)

end LinePackings.Certificates.Map
