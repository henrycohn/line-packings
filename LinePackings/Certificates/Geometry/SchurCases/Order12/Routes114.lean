module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block114
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch27

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes114
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7654, .support (SupportBatch27.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok12 (by rfl) (by rfl))⟩,
  ⟨7656, .support (SupportBatch27.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok12 (by rfl) (by rfl))⟩,
  ⟨7657, .support (SupportBatch27.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok13 (by rfl) (by rfl))⟩,
  ⟨7659, .support (SupportBatch27.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok13 (by rfl) (by rfl))⟩,
  ⟨7660, .support (SupportBatch27.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok13 (by rfl) (by rfl))⟩,
  ⟨7662, .support (SupportBatch27.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok13 (by rfl) (by rfl))⟩,
  ⟨7666, .support (SupportBatch27.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok14 (by rfl) (by rfl))⟩,
  ⟨7667, .support (SupportBatch27.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok14 (by rfl) (by rfl))⟩,
  ⟨7668, .support (SupportBatch27.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok14 (by rfl) (by rfl))⟩,
  ⟨7669, .support (SupportBatch27.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok14 (by rfl) (by rfl))⟩,
  ⟨7670, .support (SupportBatch27.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok15 (by rfl) (by rfl))⟩,
  ⟨7671, .support (SupportBatch27.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok15 (by rfl) (by rfl))⟩,
  ⟨7673, .support (SupportBatch27.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok15 (by rfl) (by rfl))⟩,
  ⟨7674, .support (SupportBatch27.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok15 (by rfl) (by rfl))⟩,
  ⟨7676, .support (SupportBatch27.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok16 (by rfl) (by rfl))⟩,
  ⟨7677, .support (SupportBatch27.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok16 (by rfl) (by rfl))⟩,
  ⟨7678, .support (SupportBatch27.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok16 (by rfl) (by rfl))⟩,
  ⟨7679, .support (SupportBatch27.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok16 (by rfl) (by rfl))⟩,
  ⟨7680, .support (SupportBatch27.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok17 (by rfl) (by rfl))⟩,
  ⟨7681, .support (SupportBatch27.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok17 (by rfl) (by rfl))⟩,
  ⟨7682, .support (SupportBatch27.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok17 (by rfl) (by rfl))⟩,
  ⟨7684, .support (SupportBatch27.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok17 (by rfl) (by rfl))⟩,
  ⟨7685, .support (SupportBatch27.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok18 (by rfl) (by rfl))⟩,
  ⟨7693, .support (SupportBatch27.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok18 (by rfl) (by rfl))⟩,
  ⟨7697, .support (SupportBatch27.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok18 (by rfl) (by rfl))⟩,
  ⟨7701, .support (SupportBatch27.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok18 (by rfl) (by rfl))⟩,
  ⟨7703, .support (SupportBatch27.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok19 (by rfl) (by rfl))⟩,
  ⟨7707, .support (SupportBatch27.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok19 (by rfl) (by rfl))⟩,
  ⟨7709, .support (SupportBatch27.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok19 (by rfl) (by rfl))⟩,
  ⟨7711, .support (SupportBatch27.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok19 (by rfl) (by rfl))⟩,
  ⟨7712, .support (SupportBatch27.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok20 (by rfl) (by rfl))⟩,
  ⟨7713, .support (SupportBatch27.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok20 (by rfl) (by rfl))⟩,
  ⟨7714, .support (SupportBatch27.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok20 (by rfl) (by rfl))⟩,
  ⟨7715, .support (SupportBatch27.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok20 (by rfl) (by rfl))⟩,
  ⟨7718, .support (SupportBatch27.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok21 (by rfl) (by rfl))⟩,
  ⟨7720, .support (SupportBatch27.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok21 (by rfl) (by rfl))⟩,
  ⟨7722, .support (SupportBatch27.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok22 (by rfl) (by rfl))⟩,
  ⟨7723, .support (SupportBatch27.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok22 (by rfl) (by rfl))⟩,
  ⟨7724, .support (SupportBatch27.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok22 (by rfl) (by rfl))⟩,
  ⟨7725, .support (SupportBatch27.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok22 (by rfl) (by rfl))⟩,
  ⟨7726, .support (SupportBatch27.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok23 (by rfl) (by rfl))⟩,
  ⟨7727, .support (SupportBatch27.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok23 (by rfl) (by rfl))⟩,
  ⟨7728, .support (SupportBatch27.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block114.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block114.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes114
