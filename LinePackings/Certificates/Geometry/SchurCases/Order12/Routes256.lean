module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block256
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes256
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14969, .support (SupportBatch54.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok10 (by rfl) (by rfl))⟩,
  ⟨14970, .support (SupportBatch54.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok10 (by rfl) (by rfl))⟩,
  ⟨14971, .support (SupportBatch54.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok11 (by rfl) (by rfl))⟩,
  ⟨14973, .support (SupportBatch54.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok11 (by rfl) (by rfl))⟩,
  ⟨14974, .support (SupportBatch54.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok11 (by rfl) (by rfl))⟩,
  ⟨14976, .support (SupportBatch54.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok11 (by rfl) (by rfl))⟩,
  ⟨14977, .support (SupportBatch54.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok12 (by rfl) (by rfl))⟩,
  ⟨14978, .support (SupportBatch54.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok12 (by rfl) (by rfl))⟩,
  ⟨14979, .support (SupportBatch54.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok12 (by rfl) (by rfl))⟩,
  ⟨14981, .support (SupportBatch54.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok12 (by rfl) (by rfl))⟩,
  ⟨14986, .support (SupportBatch54.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok13 (by rfl) (by rfl))⟩,
  ⟨14999, .support (SupportBatch54.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok13 (by rfl) (by rfl))⟩,
  ⟨15001, .support (SupportBatch54.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok13 (by rfl) (by rfl))⟩,
  ⟨15005, .support (SupportBatch54.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok13 (by rfl) (by rfl))⟩,
  ⟨15007, .support (SupportBatch54.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok14 (by rfl) (by rfl))⟩,
  ⟨15009, .support (SupportBatch54.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok14 (by rfl) (by rfl))⟩,
  ⟨15018, .support (SupportBatch54.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok15 (by rfl) (by rfl))⟩,
  ⟨15023, .support (SupportBatch54.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok15 (by rfl) (by rfl))⟩,
  ⟨15025, .support (SupportBatch54.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok15 (by rfl) (by rfl))⟩,
  ⟨15028, .support (SupportBatch54.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok16 (by rfl) (by rfl))⟩,
  ⟨15031, .support (SupportBatch54.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok16 (by rfl) (by rfl))⟩,
  ⟨15032, .support (SupportBatch54.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok16 (by rfl) (by rfl))⟩,
  ⟨15033, .support (SupportBatch54.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok16 (by rfl) (by rfl))⟩,
  ⟨15036, .support (SupportBatch54.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok17 (by rfl) (by rfl))⟩,
  ⟨15037, .support (SupportBatch54.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok17 (by rfl) (by rfl))⟩,
  ⟨15038, .support (SupportBatch54.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok17 (by rfl) (by rfl))⟩,
  ⟨15040, .support (SupportBatch54.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok17 (by rfl) (by rfl))⟩,
  ⟨15041, .support (SupportBatch54.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok18 (by rfl) (by rfl))⟩,
  ⟨15043, .support (SupportBatch54.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok18 (by rfl) (by rfl))⟩,
  ⟨15044, .support (SupportBatch54.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok18 (by rfl) (by rfl))⟩,
  ⟨15046, .support (SupportBatch54.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block256.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block256.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes256
