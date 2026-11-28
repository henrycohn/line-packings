module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block433
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch85

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes433
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨25835, .support (SupportBatch85.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok15 (by rfl) (by rfl))⟩,
  ⟨25837, .support (SupportBatch85.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok15 (by rfl) (by rfl))⟩,
  ⟨25848, .support (SupportBatch85.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok16 (by rfl) (by rfl))⟩,
  ⟨25849, .support (SupportBatch85.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok16 (by rfl) (by rfl))⟩,
  ⟨25853, .support (SupportBatch85.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok16 (by rfl) (by rfl))⟩,
  ⟨25854, .support (SupportBatch85.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok16 (by rfl) (by rfl))⟩,
  ⟨25857, .support (SupportBatch85.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok17 (by rfl) (by rfl))⟩,
  ⟨25862, .support (SupportBatch85.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok17 (by rfl) (by rfl))⟩,
  ⟨25864, .support (SupportBatch85.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok17 (by rfl) (by rfl))⟩,
  ⟨25865, .support (SupportBatch85.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok18 (by rfl) (by rfl))⟩,
  ⟨25872, .support (SupportBatch85.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok18 (by rfl) (by rfl))⟩,
  ⟨25874, .support (SupportBatch85.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok19 (by rfl) (by rfl))⟩,
  ⟨25875, .support (SupportBatch85.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok19 (by rfl) (by rfl))⟩,
  ⟨25876, .support (SupportBatch85.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok19 (by rfl) (by rfl))⟩,
  ⟨25877, .support (SupportBatch85.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok19 (by rfl) (by rfl))⟩,
  ⟨25878, .support (SupportBatch85.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok20 (by rfl) (by rfl))⟩,
  ⟨25879, .support (SupportBatch85.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok20 (by rfl) (by rfl))⟩,
  ⟨25880, .support (SupportBatch85.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok20 (by rfl) (by rfl))⟩,
  ⟨25881, .support (SupportBatch85.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok20 (by rfl) (by rfl))⟩,
  ⟨25882, .support (SupportBatch85.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok21 (by rfl) (by rfl))⟩,
  ⟨25884, .support (SupportBatch85.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok21 (by rfl) (by rfl))⟩,
  ⟨25885, .support (SupportBatch85.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok21 (by rfl) (by rfl))⟩,
  ⟨25896, .support (SupportBatch85.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok21 (by rfl) (by rfl))⟩,
  ⟨25898, .support (SupportBatch85.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok22 (by rfl) (by rfl))⟩,
  ⟨25900, .support (SupportBatch85.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok22 (by rfl) (by rfl))⟩,
  ⟨25901, .support (SupportBatch85.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok22 (by rfl) (by rfl))⟩,
  ⟨25902, .support (SupportBatch85.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok22 (by rfl) (by rfl))⟩,
  ⟨25903, .support (SupportBatch85.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok23 (by rfl) (by rfl))⟩,
  ⟨25904, .support (SupportBatch85.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok23 (by rfl) (by rfl))⟩,
  ⟨25906, .support (SupportBatch85.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok23 (by rfl) (by rfl))⟩,
  ⟨25908, .support (SupportBatch85.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block433.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block433.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes433
