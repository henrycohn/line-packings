module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block101
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch24

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes101
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6690, .support (SupportBatch24.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok1 (by rfl) (by rfl))⟩,
  ⟨6691, .support (SupportBatch24.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok1 (by rfl) (by rfl))⟩,
  ⟨6692, .support (SupportBatch24.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok2 (by rfl) (by rfl))⟩,
  ⟨6693, .support (SupportBatch24.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok2 (by rfl) (by rfl))⟩,
  ⟨6695, .support (SupportBatch24.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok2 (by rfl) (by rfl))⟩,
  ⟨6696, .support (SupportBatch24.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok2 (by rfl) (by rfl))⟩,
  ⟨6697, .support (SupportBatch24.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok3 (by rfl) (by rfl))⟩,
  ⟨6698, .support (SupportBatch24.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok3 (by rfl) (by rfl))⟩,
  ⟨6699, .support (SupportBatch24.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok3 (by rfl) (by rfl))⟩,
  ⟨6700, .support (SupportBatch24.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok3 (by rfl) (by rfl))⟩,
  ⟨6701, .support (SupportBatch24.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok4 (by rfl) (by rfl))⟩,
  ⟨6702, .support (SupportBatch24.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok4 (by rfl) (by rfl))⟩,
  ⟨6703, .support (SupportBatch24.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok4 (by rfl) (by rfl))⟩,
  ⟨6705, .support (SupportBatch24.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok4 (by rfl) (by rfl))⟩,
  ⟨6706, .support (SupportBatch24.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok5 (by rfl) (by rfl))⟩,
  ⟨6707, .support (SupportBatch24.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok5 (by rfl) (by rfl))⟩,
  ⟨6708, .support (SupportBatch24.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok5 (by rfl) (by rfl))⟩,
  ⟨6709, .support (SupportBatch24.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok5 (by rfl) (by rfl))⟩,
  ⟨6710, .support (SupportBatch24.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok6 (by rfl) (by rfl))⟩,
  ⟨6712, .support (SupportBatch24.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok6 (by rfl) (by rfl))⟩,
  ⟨6716, .support (SupportBatch24.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok6 (by rfl) (by rfl))⟩,
  ⟨6718, .support (SupportBatch24.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok6 (by rfl) (by rfl))⟩,
  ⟨6719, .support (SupportBatch24.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok7 (by rfl) (by rfl))⟩,
  ⟨6720, .support (SupportBatch24.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok7 (by rfl) (by rfl))⟩,
  ⟨6722, .support (SupportBatch24.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok7 (by rfl) (by rfl))⟩,
  ⟨6726, .support (SupportBatch24.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok7 (by rfl) (by rfl))⟩,
  ⟨6728, .support (SupportBatch24.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok8 (by rfl) (by rfl))⟩,
  ⟨6729, .support (SupportBatch24.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok8 (by rfl) (by rfl))⟩,
  ⟨6730, .support (SupportBatch24.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok8 (by rfl) (by rfl))⟩,
  ⟨6731, .support (SupportBatch24.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok8 (by rfl) (by rfl))⟩,
  ⟨6732, .support (SupportBatch24.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok9 (by rfl) (by rfl))⟩,
  ⟨6734, .support (SupportBatch24.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok9 (by rfl) (by rfl))⟩,
  ⟨6735, .support (SupportBatch24.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok9 (by rfl) (by rfl))⟩,
  ⟨6736, .support (SupportBatch24.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok9 (by rfl) (by rfl))⟩,
  ⟨6737, .support (SupportBatch24.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok10 (by rfl) (by rfl))⟩,
  ⟨6738, .support (SupportBatch24.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok10 (by rfl) (by rfl))⟩,
  ⟨6739, .support (SupportBatch24.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok10 (by rfl) (by rfl))⟩,
  ⟨6740, .support (SupportBatch24.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok10 (by rfl) (by rfl))⟩,
  ⟨6741, .support (SupportBatch24.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok11 (by rfl) (by rfl))⟩,
  ⟨6742, .support (SupportBatch24.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok11 (by rfl) (by rfl))⟩,
  ⟨6743, .support (SupportBatch24.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok11 (by rfl) (by rfl))⟩,
  ⟨6744, .support (SupportBatch24.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok11 (by rfl) (by rfl))⟩,
  ⟨6745, .support (SupportBatch24.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok12 (by rfl) (by rfl))⟩,
  ⟨6746, .support (SupportBatch24.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block101.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block101.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes101
