module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block180
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes180
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10788, .support (SupportBatch39.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok16 (by rfl) (by rfl))⟩,
  ⟨10789, .support (SupportBatch39.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok16 (by rfl) (by rfl))⟩,
  ⟨10790, .support (SupportBatch39.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok16 (by rfl) (by rfl))⟩,
  ⟨10792, .support (SupportBatch39.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok16 (by rfl) (by rfl))⟩,
  ⟨10793, .support (SupportBatch39.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok17 (by rfl) (by rfl))⟩,
  ⟨10794, .support (SupportBatch39.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok17 (by rfl) (by rfl))⟩,
  ⟨10795, .support (SupportBatch39.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok17 (by rfl) (by rfl))⟩,
  ⟨10796, .support (SupportBatch39.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok17 (by rfl) (by rfl))⟩,
  ⟨10797, .support (SupportBatch39.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok18 (by rfl) (by rfl))⟩,
  ⟨10798, .support (SupportBatch39.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok18 (by rfl) (by rfl))⟩,
  ⟨10799, .support (SupportBatch39.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok18 (by rfl) (by rfl))⟩,
  ⟨10800, .support (SupportBatch39.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok18 (by rfl) (by rfl))⟩,
  ⟨10801, .support (SupportBatch39.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok19 (by rfl) (by rfl))⟩,
  ⟨10802, .support (SupportBatch39.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok19 (by rfl) (by rfl))⟩,
  ⟨10803, .support (SupportBatch39.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok19 (by rfl) (by rfl))⟩,
  ⟨10804, .support (SupportBatch39.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok19 (by rfl) (by rfl))⟩,
  ⟨10805, .support (SupportBatch39.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok20 (by rfl) (by rfl))⟩,
  ⟨10806, .support (SupportBatch39.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok20 (by rfl) (by rfl))⟩,
  ⟨10807, .support (SupportBatch39.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok20 (by rfl) (by rfl))⟩,
  ⟨10809, .support (SupportBatch39.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok20 (by rfl) (by rfl))⟩,
  ⟨10810, .support (SupportBatch39.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok21 (by rfl) (by rfl))⟩,
  ⟨10811, .support (SupportBatch39.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok21 (by rfl) (by rfl))⟩,
  ⟨10812, .support (SupportBatch39.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok21 (by rfl) (by rfl))⟩,
  ⟨10813, .support (SupportBatch39.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok21 (by rfl) (by rfl))⟩,
  ⟨10814, .support (SupportBatch39.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok22 (by rfl) (by rfl))⟩,
  ⟨10815, .support (SupportBatch39.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok22 (by rfl) (by rfl))⟩,
  ⟨10817, .support (SupportBatch39.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok22 (by rfl) (by rfl))⟩,
  ⟨10818, .support (SupportBatch39.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok22 (by rfl) (by rfl))⟩,
  ⟨10819, .support (SupportBatch39.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok23 (by rfl) (by rfl))⟩,
  ⟨10827, .support (SupportBatch39.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok23 (by rfl) (by rfl))⟩,
  ⟨10829, .support (SupportBatch39.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok23 (by rfl) (by rfl))⟩,
  ⟨10830, .support (SupportBatch39.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok23 (by rfl) (by rfl))⟩,
  ⟨10831, .support (SupportBatch39.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok24 (by rfl) (by rfl))⟩,
  ⟨10832, .support (SupportBatch39.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok24 (by rfl) (by rfl))⟩,
  ⟨10833, .support (SupportBatch39.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok24 (by rfl) (by rfl))⟩,
  ⟨10834, .support (SupportBatch39.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok24 (by rfl) (by rfl))⟩,
  ⟨10835, .support (SupportBatch39.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok25 (by rfl) (by rfl))⟩,
  ⟨10837, .support (SupportBatch39.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok25 (by rfl) (by rfl))⟩,
  ⟨10838, .support (SupportBatch39.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok25 (by rfl) (by rfl))⟩,
  ⟨10839, .support (SupportBatch39.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok25 (by rfl) (by rfl))⟩,
  ⟨10840, .support (SupportBatch39.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok26 (by rfl) (by rfl))⟩,
  ⟨10841, .support (SupportBatch39.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok26 (by rfl) (by rfl))⟩,
  ⟨10843, .support (SupportBatch39.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok26 (by rfl) (by rfl))⟩,
  ⟨10844, .support (SupportBatch39.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block180.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block180.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes180
