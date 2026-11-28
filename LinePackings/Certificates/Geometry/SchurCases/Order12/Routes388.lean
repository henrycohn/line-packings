module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block388
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch76

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes388
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21709, .support (SupportBatch76.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok11 (by rfl) (by rfl))⟩,
  ⟨21711, .support (SupportBatch76.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok11 (by rfl) (by rfl))⟩,
  ⟨21712, .support (SupportBatch76.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok11 (by rfl) (by rfl))⟩,
  ⟨21713, .support (SupportBatch76.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok11 (by rfl) (by rfl))⟩,
  ⟨21714, .support (SupportBatch76.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok12 (by rfl) (by rfl))⟩,
  ⟨21715, .support (SupportBatch76.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok12 (by rfl) (by rfl))⟩,
  ⟨21716, .support (SupportBatch76.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok12 (by rfl) (by rfl))⟩,
  ⟨21718, .support (SupportBatch76.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok12 (by rfl) (by rfl))⟩,
  ⟨21719, .support (SupportBatch76.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok13 (by rfl) (by rfl))⟩,
  ⟨21721, .support (SupportBatch76.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok13 (by rfl) (by rfl))⟩,
  ⟨21724, .support (SupportBatch76.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok13 (by rfl) (by rfl))⟩,
  ⟨21726, .support (SupportBatch76.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok14 (by rfl) (by rfl))⟩,
  ⟨21730, .support (SupportBatch76.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok14 (by rfl) (by rfl))⟩,
  ⟨21731, .support (SupportBatch76.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok14 (by rfl) (by rfl))⟩,
  ⟨21744, .support (SupportBatch76.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok14 (by rfl) (by rfl))⟩,
  ⟨21745, .support (SupportBatch76.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok15 (by rfl) (by rfl))⟩,
  ⟨21747, .support (SupportBatch76.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok15 (by rfl) (by rfl))⟩,
  ⟨21751, .support (SupportBatch76.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok15 (by rfl) (by rfl))⟩,
  ⟨21754, .support (SupportBatch76.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block388.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block388.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes388
