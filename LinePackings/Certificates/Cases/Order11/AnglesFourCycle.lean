module

public import LinePackings.Certificates.Map.AngleSound
public import LinePackings.Certificates.Cases.Order11.AnglesFourCycleBatch0

/-! # Checked AnglesFourCycle certificates for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11 LinePackings

def anglecIdx11 : List Nat :=
  AnglesFourCycleBatch0.idx0

theorem anglec11 : ∀ i ∈ anglecIdx11, Infeasible par11c (entry tab11 i) :=
  (angleChunk_sound AnglesFourCycleBatch0.ok0)

end LinePackings.Certificates.Map
