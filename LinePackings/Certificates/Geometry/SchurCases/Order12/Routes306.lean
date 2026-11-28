module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block306
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch63

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes306
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18094, .support (SupportBatch63.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok11 (by rfl) (by rfl))⟩,
  ⟨18095, .support (SupportBatch63.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok11 (by rfl) (by rfl))⟩,
  ⟨18096, .support (SupportBatch63.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok12 (by rfl) (by rfl))⟩,
  ⟨18097, .support (SupportBatch63.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok12 (by rfl) (by rfl))⟩,
  ⟨18098, .support (SupportBatch63.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok12 (by rfl) (by rfl))⟩,
  ⟨18099, .support (SupportBatch63.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok12 (by rfl) (by rfl))⟩,
  ⟨18100, .support (SupportBatch63.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok13 (by rfl) (by rfl))⟩,
  ⟨18101, .support (SupportBatch63.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok13 (by rfl) (by rfl))⟩,
  ⟨18103, .support (SupportBatch63.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok13 (by rfl) (by rfl))⟩,
  ⟨18104, .support (SupportBatch63.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok13 (by rfl) (by rfl))⟩,
  ⟨18105, .support (SupportBatch63.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok14 (by rfl) (by rfl))⟩,
  ⟨18106, .support (SupportBatch63.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok14 (by rfl) (by rfl))⟩,
  ⟨18107, .support (SupportBatch63.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok14 (by rfl) (by rfl))⟩,
  ⟨18111, .support (SupportBatch63.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok14 (by rfl) (by rfl))⟩,
  ⟨18112, .support (SupportBatch63.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok15 (by rfl) (by rfl))⟩,
  ⟨18114, .support (SupportBatch63.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok15 (by rfl) (by rfl))⟩,
  ⟨18117, .support (SupportBatch63.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok16 (by rfl) (by rfl))⟩,
  ⟨18118, .support (SupportBatch63.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok16 (by rfl) (by rfl))⟩,
  ⟨18119, .support (SupportBatch63.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok16 (by rfl) (by rfl))⟩,
  ⟨18120, .support (SupportBatch63.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok16 (by rfl) (by rfl))⟩,
  ⟨18121, .support (SupportBatch63.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok17 (by rfl) (by rfl))⟩,
  ⟨18122, .support (SupportBatch63.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok17 (by rfl) (by rfl))⟩,
  ⟨18123, .support (SupportBatch63.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok17 (by rfl) (by rfl))⟩,
  ⟨18125, .support (SupportBatch63.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok17 (by rfl) (by rfl))⟩,
  ⟨18126, .support (SupportBatch63.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block306.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block306.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes306
