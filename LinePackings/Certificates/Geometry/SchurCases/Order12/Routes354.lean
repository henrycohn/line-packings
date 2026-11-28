module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block354
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch71

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes354
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19708, .support (SupportBatch71.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok1 (by rfl) (by rfl))⟩,
  ⟨19709, .support (SupportBatch71.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok1 (by rfl) (by rfl))⟩,
  ⟨19710, .support (SupportBatch71.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok2 (by rfl) (by rfl))⟩,
  ⟨19711, .support (SupportBatch71.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok2 (by rfl) (by rfl))⟩,
  ⟨19712, .support (SupportBatch71.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok2 (by rfl) (by rfl))⟩,
  ⟨19713, .support (SupportBatch71.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok2 (by rfl) (by rfl))⟩,
  ⟨19714, .support (SupportBatch71.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok3 (by rfl) (by rfl))⟩,
  ⟨19715, .support (SupportBatch71.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok3 (by rfl) (by rfl))⟩,
  ⟨19716, .support (SupportBatch71.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok3 (by rfl) (by rfl))⟩,
  ⟨19717, .support (SupportBatch71.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok3 (by rfl) (by rfl))⟩,
  ⟨19718, .support (SupportBatch71.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok4 (by rfl) (by rfl))⟩,
  ⟨19719, .support (SupportBatch71.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok4 (by rfl) (by rfl))⟩,
  ⟨19720, .support (SupportBatch71.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok4 (by rfl) (by rfl))⟩,
  ⟨19721, .support (SupportBatch71.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok4 (by rfl) (by rfl))⟩,
  ⟨19722, .support (SupportBatch71.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok5 (by rfl) (by rfl))⟩,
  ⟨19723, .support (SupportBatch71.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok5 (by rfl) (by rfl))⟩,
  ⟨19725, .support (SupportBatch71.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok5 (by rfl) (by rfl))⟩,
  ⟨19726, .support (SupportBatch71.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok5 (by rfl) (by rfl))⟩,
  ⟨19727, .support (SupportBatch71.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok6 (by rfl) (by rfl))⟩,
  ⟨19728, .support (SupportBatch71.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok6 (by rfl) (by rfl))⟩,
  ⟨19729, .support (SupportBatch71.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok6 (by rfl) (by rfl))⟩,
  ⟨19730, .support (SupportBatch71.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok6 (by rfl) (by rfl))⟩,
  ⟨19731, .support (SupportBatch71.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok7 (by rfl) (by rfl))⟩,
  ⟨19732, .support (SupportBatch71.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok7 (by rfl) (by rfl))⟩,
  ⟨19733, .support (SupportBatch71.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok7 (by rfl) (by rfl))⟩,
  ⟨19734, .support (SupportBatch71.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok7 (by rfl) (by rfl))⟩,
  ⟨19735, .support (SupportBatch71.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok8 (by rfl) (by rfl))⟩,
  ⟨19736, .support (SupportBatch71.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok8 (by rfl) (by rfl))⟩,
  ⟨19738, .support (SupportBatch71.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok8 (by rfl) (by rfl))⟩,
  ⟨19739, .support (SupportBatch71.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok9 (by rfl) (by rfl))⟩,
  ⟨19740, .support (SupportBatch71.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok9 (by rfl) (by rfl))⟩,
  ⟨19741, .support (SupportBatch71.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok9 (by rfl) (by rfl))⟩,
  ⟨19742, .support (SupportBatch71.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok9 (by rfl) (by rfl))⟩,
  ⟨19745, .support (SupportBatch71.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok10 (by rfl) (by rfl))⟩,
  ⟨19746, .support (SupportBatch71.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok10 (by rfl) (by rfl))⟩,
  ⟨19747, .support (SupportBatch71.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok10 (by rfl) (by rfl))⟩,
  ⟨19748, .support (SupportBatch71.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch71.ok11 (by rfl) (by rfl))⟩,
  ⟨19749, .support (SupportBatch71.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch71.ok11 (by rfl) (by rfl))⟩,
  ⟨19750, .support (SupportBatch71.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block354.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block354.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes354
