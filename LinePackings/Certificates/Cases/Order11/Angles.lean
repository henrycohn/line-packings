module

public import LinePackings.Certificates.Map.AngleSound
public import LinePackings.Certificates.Cases.Order11.AnglesBatch0

/-! # Checked Angles certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

def angleIdx11 : List Nat :=
  AnglesBatch0.idx0

theorem angle11 : ∀ i ∈ angleIdx11, Infeasible par11 (entry tab11 i) :=
  (angleChunk_sound AnglesBatch0.ok0)

end LinePackings.Certificates.Map
