module

public import LinePackings.Certificates.Cases.LocalAngleRows
public import LinePackings.Certificates.Cases.Order11.AnglesFourCycle

/-! # Local polygon angle exclusions in the 11-line catalogue

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk LinePackings.Certificates.Cases.Order11

def anglecLocalRows11_0 : List Nat :=
  AnglesFourCycleBatch0.localIdx0

private theorem anglecLocalProof11_0 : ∀ i ∈ anglecLocalRows11_0, LocallyInfeasible par11c (entry tab11 i) :=
  (angleChunk_local AnglesFourCycleBatch0.ok0 AnglesFourCycleBatch0.localOk0)

def anglecLocalIdx11 : List Nat :=
  anglecLocalRows11_0

theorem anglecLocal11 : ∀ i ∈ anglecLocalIdx11, LocallyInfeasible par11c (entry tab11 i) :=
  anglecLocalProof11_0

theorem anglecLocal_count11 : anglecLocalIdx11.length = 14 := by decide +kernel

theorem anglecLocal_all11 : anglecLocalIdx11 = anglecIdx11 := by decide +kernel

end LinePackings.Certificates.Map
