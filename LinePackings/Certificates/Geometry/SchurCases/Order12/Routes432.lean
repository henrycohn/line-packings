module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block432
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch85

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes432
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨25712, .support (SupportBatch85.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok5 (by rfl) (by rfl))⟩,
  ⟨25713, .support (SupportBatch85.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok5 (by rfl) (by rfl))⟩,
  ⟨25714, .support (SupportBatch85.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok6 (by rfl) (by rfl))⟩,
  ⟨25729, .support (SupportBatch85.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok6 (by rfl) (by rfl))⟩,
  ⟨25731, .support (SupportBatch85.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok6 (by rfl) (by rfl))⟩,
  ⟨25733, .support (SupportBatch85.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok6 (by rfl) (by rfl))⟩,
  ⟨25734, .support (SupportBatch85.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok7 (by rfl) (by rfl))⟩,
  ⟨25735, .support (SupportBatch85.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok7 (by rfl) (by rfl))⟩,
  ⟨25736, .support (SupportBatch85.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok7 (by rfl) (by rfl))⟩,
  ⟨25739, .support (SupportBatch85.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok7 (by rfl) (by rfl))⟩,
  ⟨25750, .support (SupportBatch85.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok8 (by rfl) (by rfl))⟩,
  ⟨25752, .support (SupportBatch85.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok8 (by rfl) (by rfl))⟩,
  ⟨25754, .support (SupportBatch85.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok8 (by rfl) (by rfl))⟩,
  ⟨25755, .support (SupportBatch85.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok8 (by rfl) (by rfl))⟩,
  ⟨25765, .support (SupportBatch85.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok9 (by rfl) (by rfl))⟩,
  ⟨25768, .support (SupportBatch85.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok9 (by rfl) (by rfl))⟩,
  ⟨25772, .support (SupportBatch85.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok9 (by rfl) (by rfl))⟩,
  ⟨25781, .support (SupportBatch85.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok10 (by rfl) (by rfl))⟩,
  ⟨25789, .support (SupportBatch85.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok10 (by rfl) (by rfl))⟩,
  ⟨25790, .support (SupportBatch85.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok10 (by rfl) (by rfl))⟩,
  ⟨25792, .support (SupportBatch85.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok11 (by rfl) (by rfl))⟩,
  ⟨25804, .support (SupportBatch85.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok12 (by rfl) (by rfl))⟩,
  ⟨25805, .support (SupportBatch85.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok12 (by rfl) (by rfl))⟩,
  ⟨25806, .support (SupportBatch85.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok12 (by rfl) (by rfl))⟩,
  ⟨25808, .support (SupportBatch85.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok12 (by rfl) (by rfl))⟩,
  ⟨25809, .support (SupportBatch85.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok13 (by rfl) (by rfl))⟩,
  ⟨25810, .support (SupportBatch85.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok13 (by rfl) (by rfl))⟩,
  ⟨25811, .support (SupportBatch85.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok13 (by rfl) (by rfl))⟩,
  ⟨25815, .support (SupportBatch85.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok13 (by rfl) (by rfl))⟩,
  ⟨25817, .support (SupportBatch85.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok14 (by rfl) (by rfl))⟩,
  ⟨25826, .support (SupportBatch85.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok14 (by rfl) (by rfl))⟩,
  ⟨25831, .support (SupportBatch85.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok14 (by rfl) (by rfl))⟩,
  ⟨25834, .support (SupportBatch85.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block432.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block432.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes432
