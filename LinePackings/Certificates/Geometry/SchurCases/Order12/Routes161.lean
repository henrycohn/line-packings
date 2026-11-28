module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block161
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes161
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10019, .support (SupportBatch36.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok7 (by rfl) (by rfl))⟩,
  ⟨10021, .support (SupportBatch36.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok7 (by rfl) (by rfl))⟩,
  ⟨10022, .support (SupportBatch36.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok8 (by rfl) (by rfl))⟩,
  ⟨10024, .support (SupportBatch36.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok8 (by rfl) (by rfl))⟩,
  ⟨10026, .support (SupportBatch36.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok8 (by rfl) (by rfl))⟩,
  ⟨10027, .support (SupportBatch36.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok8 (by rfl) (by rfl))⟩,
  ⟨10028, .support (SupportBatch36.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok9 (by rfl) (by rfl))⟩,
  ⟨10030, .support (SupportBatch36.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok9 (by rfl) (by rfl))⟩,
  ⟨10031, .support (SupportBatch36.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok9 (by rfl) (by rfl))⟩,
  ⟨10032, .support (SupportBatch36.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok9 (by rfl) (by rfl))⟩,
  ⟨10033, .support (SupportBatch36.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok10 (by rfl) (by rfl))⟩,
  ⟨10034, .support (SupportBatch36.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok10 (by rfl) (by rfl))⟩,
  ⟨10035, .support (SupportBatch36.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok10 (by rfl) (by rfl))⟩,
  ⟨10036, .support (SupportBatch36.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok10 (by rfl) (by rfl))⟩,
  ⟨10038, .support (SupportBatch36.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok11 (by rfl) (by rfl))⟩,
  ⟨10039, .support (SupportBatch36.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok11 (by rfl) (by rfl))⟩,
  ⟨10041, .support (SupportBatch36.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok11 (by rfl) (by rfl))⟩,
  ⟨10043, .support (SupportBatch36.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok11 (by rfl) (by rfl))⟩,
  ⟨10044, .support (SupportBatch36.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok12 (by rfl) (by rfl))⟩,
  ⟨10045, .support (SupportBatch36.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok12 (by rfl) (by rfl))⟩,
  ⟨10046, .support (SupportBatch36.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok12 (by rfl) (by rfl))⟩,
  ⟨10048, .support (SupportBatch36.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok12 (by rfl) (by rfl))⟩,
  ⟨10049, .support (SupportBatch36.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok13 (by rfl) (by rfl))⟩,
  ⟨10050, .support (SupportBatch36.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok13 (by rfl) (by rfl))⟩,
  ⟨10051, .support (SupportBatch36.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok13 (by rfl) (by rfl))⟩,
  ⟨10052, .support (SupportBatch36.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block161.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block161.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes161
