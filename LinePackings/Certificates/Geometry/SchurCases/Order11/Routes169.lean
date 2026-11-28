module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block169
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes169
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24381, .support (SupportBatch49.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok10 (by rfl) (by rfl))⟩,
  ⟨24382, .support (SupportBatch49.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok10 (by rfl) (by rfl))⟩,
  ⟨24384, .support (SupportBatch49.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok10 (by rfl) (by rfl))⟩,
  ⟨24387, .support (SupportBatch49.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok11 (by rfl) (by rfl))⟩,
  ⟨24395, .support (SupportBatch49.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok11 (by rfl) (by rfl))⟩,
  ⟨24396, .support (SupportBatch49.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok11 (by rfl) (by rfl))⟩,
  ⟨24398, .support (SupportBatch49.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok11 (by rfl) (by rfl))⟩,
  ⟨24403, .support (SupportBatch49.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok12 (by rfl) (by rfl))⟩,
  ⟨24411, .support (SupportBatch49.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok12 (by rfl) (by rfl))⟩,
  ⟨24413, .support (SupportBatch49.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok12 (by rfl) (by rfl))⟩,
  ⟨24414, .support (SupportBatch49.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok12 (by rfl) (by rfl))⟩,
  ⟨24415, .support (SupportBatch49.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok13 (by rfl) (by rfl))⟩,
  ⟨24417, .support (SupportBatch49.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok13 (by rfl) (by rfl))⟩,
  ⟨24419, .support (SupportBatch49.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok13 (by rfl) (by rfl))⟩,
  ⟨24428, .support (SupportBatch49.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok13 (by rfl) (by rfl))⟩,
  ⟨24429, .support (SupportBatch49.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok14 (by rfl) (by rfl))⟩,
  ⟨24434, .support (SupportBatch49.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok14 (by rfl) (by rfl))⟩,
  ⟨24437, .support (SupportBatch49.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok14 (by rfl) (by rfl))⟩,
  ⟨24441, .support (SupportBatch49.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok14 (by rfl) (by rfl))⟩,
  ⟨24442, .support (SupportBatch49.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok15 (by rfl) (by rfl))⟩,
  ⟨24469, .support (SupportBatch49.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok15 (by rfl) (by rfl))⟩,
  ⟨24470, .support (SupportBatch49.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok15 (by rfl) (by rfl))⟩,
  ⟨24471, .support (SupportBatch49.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok16 (by rfl) (by rfl))⟩,
  ⟨24472, .support (SupportBatch49.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok16 (by rfl) (by rfl))⟩,
  ⟨24473, .support (SupportBatch49.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok16 (by rfl) (by rfl))⟩,
  ⟨24475, .support (SupportBatch49.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok16 (by rfl) (by rfl))⟩,
  ⟨24478, .support (SupportBatch49.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok17 (by rfl) (by rfl))⟩,
  ⟨24479, .support (SupportBatch49.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok17 (by rfl) (by rfl))⟩,
  ⟨24490, .support (SupportBatch49.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok17 (by rfl) (by rfl))⟩,
  ⟨24503, .support (SupportBatch49.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok17 (by rfl) (by rfl))⟩,
  ⟨24507, .support (SupportBatch49.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok18 (by rfl) (by rfl))⟩,
  ⟨24513, .support (SupportBatch49.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok18 (by rfl) (by rfl))⟩,
  ⟨24516, .support (SupportBatch49.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block169.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block169.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes169
