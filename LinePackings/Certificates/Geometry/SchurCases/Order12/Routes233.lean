module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block233
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes233
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13201, .support (SupportBatch49.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok7 (by rfl) (by rfl))⟩,
  ⟨13203, .support (SupportBatch49.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok8 (by rfl) (by rfl))⟩,
  ⟨13205, .support (SupportBatch49.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok8 (by rfl) (by rfl))⟩,
  ⟨13206, .support (SupportBatch49.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok8 (by rfl) (by rfl))⟩,
  ⟨13207, .support (SupportBatch49.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok8 (by rfl) (by rfl))⟩,
  ⟨13208, .support (SupportBatch49.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok9 (by rfl) (by rfl))⟩,
  ⟨13209, .support (SupportBatch49.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok9 (by rfl) (by rfl))⟩,
  ⟨13210, .support (SupportBatch49.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok9 (by rfl) (by rfl))⟩,
  ⟨13211, .support (SupportBatch49.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok9 (by rfl) (by rfl))⟩,
  ⟨13212, .support (SupportBatch49.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok10 (by rfl) (by rfl))⟩,
  ⟨13213, .support (SupportBatch49.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok10 (by rfl) (by rfl))⟩,
  ⟨13214, .support (SupportBatch49.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok10 (by rfl) (by rfl))⟩,
  ⟨13216, .support (SupportBatch49.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok10 (by rfl) (by rfl))⟩,
  ⟨13217, .support (SupportBatch49.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok11 (by rfl) (by rfl))⟩,
  ⟨13222, .support (SupportBatch49.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok12 (by rfl) (by rfl))⟩,
  ⟨13226, .support (SupportBatch49.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok12 (by rfl) (by rfl))⟩,
  ⟨13234, .support (SupportBatch49.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok14 (by rfl) (by rfl))⟩,
  ⟨13235, .support (SupportBatch49.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok14 (by rfl) (by rfl))⟩,
  ⟨13238, .support (SupportBatch49.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok15 (by rfl) (by rfl))⟩,
  ⟨13240, .support (SupportBatch49.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok15 (by rfl) (by rfl))⟩,
  ⟨13241, .support (SupportBatch49.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok16 (by rfl) (by rfl))⟩,
  ⟨13243, .support (SupportBatch49.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok16 (by rfl) (by rfl))⟩,
  ⟨13245, .support (SupportBatch49.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok16 (by rfl) (by rfl))⟩,
  ⟨13246, .support (SupportBatch49.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok17 (by rfl) (by rfl))⟩,
  ⟨13247, .support (SupportBatch49.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok17 (by rfl) (by rfl))⟩,
  ⟨13248, .support (SupportBatch49.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok17 (by rfl) (by rfl))⟩,
  ⟨13249, .support (SupportBatch49.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block233.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block233.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes233
