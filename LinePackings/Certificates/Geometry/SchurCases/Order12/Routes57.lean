module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block57
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes57
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4047, .support (SupportBatch14.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok10 (by rfl) (by rfl))⟩,
  ⟨4048, .support (SupportBatch14.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok11 (by rfl) (by rfl))⟩,
  ⟨4050, .support (SupportBatch14.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok11 (by rfl) (by rfl))⟩,
  ⟨4052, .support (SupportBatch14.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok11 (by rfl) (by rfl))⟩,
  ⟨4053, .support (SupportBatch14.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok11 (by rfl) (by rfl))⟩,
  ⟨4054, .support (SupportBatch14.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok12 (by rfl) (by rfl))⟩,
  ⟨4058, .support (SupportBatch14.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok12 (by rfl) (by rfl))⟩,
  ⟨4059, .support (SupportBatch14.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok12 (by rfl) (by rfl))⟩,
  ⟨4060, .support (SupportBatch14.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok12 (by rfl) (by rfl))⟩,
  ⟨4061, .support (SupportBatch14.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok13 (by rfl) (by rfl))⟩,
  ⟨4063, .support (SupportBatch14.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok13 (by rfl) (by rfl))⟩,
  ⟨4064, .support (SupportBatch14.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok13 (by rfl) (by rfl))⟩,
  ⟨4065, .support (SupportBatch14.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok13 (by rfl) (by rfl))⟩,
  ⟨4069, .support (SupportBatch14.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok14 (by rfl) (by rfl))⟩,
  ⟨4071, .support (SupportBatch14.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok14 (by rfl) (by rfl))⟩,
  ⟨4072, .support (SupportBatch14.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok14 (by rfl) (by rfl))⟩,
  ⟨4073, .support (SupportBatch14.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok14 (by rfl) (by rfl))⟩,
  ⟨4074, .support (SupportBatch14.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok15 (by rfl) (by rfl))⟩,
  ⟨4076, .support (SupportBatch14.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok15 (by rfl) (by rfl))⟩,
  ⟨4077, .support (SupportBatch14.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok15 (by rfl) (by rfl))⟩,
  ⟨4078, .support (SupportBatch14.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok15 (by rfl) (by rfl))⟩,
  ⟨4079, .support (SupportBatch14.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok16 (by rfl) (by rfl))⟩,
  ⟨4081, .support (SupportBatch14.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok16 (by rfl) (by rfl))⟩,
  ⟨4082, .support (SupportBatch14.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok16 (by rfl) (by rfl))⟩,
  ⟨4083, .support (SupportBatch14.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok16 (by rfl) (by rfl))⟩,
  ⟨4084, .support (SupportBatch14.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok17 (by rfl) (by rfl))⟩,
  ⟨4087, .support (SupportBatch14.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok17 (by rfl) (by rfl))⟩,
  ⟨4088, .support (SupportBatch14.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok17 (by rfl) (by rfl))⟩,
  ⟨4089, .support (SupportBatch14.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok17 (by rfl) (by rfl))⟩,
  ⟨4090, .support (SupportBatch14.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block57.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block57.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes57
