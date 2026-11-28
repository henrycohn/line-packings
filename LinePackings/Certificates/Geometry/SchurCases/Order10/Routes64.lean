module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block64
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes64
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨5289, .support (SupportBatch7.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨5291, .support (SupportBatch7.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨5297, .support (SupportBatch7.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨5303, .support (SupportBatch7.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok16 (by rfl) (by rfl))⟩,
  ⟨5313, .support (SupportBatch7.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok16 (by rfl) (by rfl))⟩,
  ⟨5314, .support (SupportBatch7.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok16 (by rfl) (by rfl))⟩,
  ⟨5317, .support (SupportBatch7.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok16 (by rfl) (by rfl))⟩,
  ⟨5324, .support (SupportBatch7.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok17 (by rfl) (by rfl))⟩,
  ⟨5329, .support (SupportBatch7.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok17 (by rfl) (by rfl))⟩,
  ⟨5336, .support (SupportBatch7.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok17 (by rfl) (by rfl))⟩,
  ⟨5433, .support (SupportBatch7.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok17 (by rfl) (by rfl))⟩,
  ⟨5451, .support (SupportBatch7.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok18 (by rfl) (by rfl))⟩,
  ⟨5462, .support (SupportBatch7.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok18 (by rfl) (by rfl))⟩,
  ⟨5503, .support (SupportBatch7.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok18 (by rfl) (by rfl))⟩,
  ⟨5510, .support (SupportBatch7.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok18 (by rfl) (by rfl))⟩,
  ⟨5516, .support (SupportBatch7.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok19 (by rfl) (by rfl))⟩,
  ⟨5523, .support (SupportBatch7.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok19 (by rfl) (by rfl))⟩,
  ⟨5536, .support (SupportBatch7.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok19 (by rfl) (by rfl))⟩,
  ⟨5552, .support (SupportBatch7.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok19 (by rfl) (by rfl))⟩,
  ⟨5557, .support (SupportBatch7.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok20 (by rfl) (by rfl))⟩,
  ⟨5652, .support (SupportBatch7.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block64.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block64.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes64
