module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block350
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch70

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes350
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19563, .support (SupportBatch70.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok10 (by rfl) (by rfl))⟩,
  ⟨19573, .support (SupportBatch70.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok12 (by rfl) (by rfl))⟩,
  ⟨19576, .support (SupportBatch70.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok12 (by rfl) (by rfl))⟩,
  ⟨19577, .support (SupportBatch70.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok13 (by rfl) (by rfl))⟩,
  ⟨19581, .support (SupportBatch70.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok13 (by rfl) (by rfl))⟩,
  ⟨19582, .support (SupportBatch70.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok13 (by rfl) (by rfl))⟩,
  ⟨19583, .support (SupportBatch70.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok14 (by rfl) (by rfl))⟩,
  ⟨19586, .support (SupportBatch70.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok14 (by rfl) (by rfl))⟩,
  ⟨19587, .support (SupportBatch70.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok15 (by rfl) (by rfl))⟩,
  ⟨19588, .support (SupportBatch70.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok15 (by rfl) (by rfl))⟩,
  ⟨19590, .support (SupportBatch70.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok15 (by rfl) (by rfl))⟩,
  ⟨19592, .support (SupportBatch70.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok15 (by rfl) (by rfl))⟩,
  ⟨19593, .support (SupportBatch70.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok16 (by rfl) (by rfl))⟩,
  ⟨19595, .support (SupportBatch70.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok16 (by rfl) (by rfl))⟩,
  ⟨19596, .support (SupportBatch70.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok16 (by rfl) (by rfl))⟩,
  ⟨19597, .support (SupportBatch70.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch70.ok16 (by rfl) (by rfl))⟩,
  ⟨19598, .support (SupportBatch70.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok17 (by rfl) (by rfl))⟩,
  ⟨19599, .support (SupportBatch70.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok17 (by rfl) (by rfl))⟩,
  ⟨19600, .support (SupportBatch70.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok17 (by rfl) (by rfl))⟩,
  ⟨19603, .support (SupportBatch70.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch70.ok18 (by rfl) (by rfl))⟩,
  ⟨19604, .support (SupportBatch70.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch70.ok18 (by rfl) (by rfl))⟩,
  ⟨19605, .support (SupportBatch70.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch70.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block350.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block350.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes350
