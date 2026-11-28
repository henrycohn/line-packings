module

public import LinePackings.Certificates.Cases.LocalAngleRows
public import LinePackings.Certificates.Cases.Order11.Angles

/-! # Local polygon angle exclusions in the 11-line catalogue

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11

def angleLocalRows11_0 : List Nat :=
  AnglesBatch0.localIdx0

private theorem angleLocalProof11_0 : ∀ i ∈ angleLocalRows11_0, LocallyInfeasible par11 (entry tab11 i) :=
  (angleChunk_local AnglesBatch0.ok0 AnglesBatch0.localOk0)

def angleLocalIdx11 : List Nat :=
  angleLocalRows11_0

theorem angleLocal11 : ∀ i ∈ angleLocalIdx11, LocallyInfeasible par11 (entry tab11 i) :=
  angleLocalProof11_0

theorem angleLocal_count11 : angleLocalIdx11.length = 1 := by decide +kernel

theorem angleLocal_all11 : angleLocalIdx11 = angleIdx11 := by decide +kernel

end LinePackings.Certificates.Map
