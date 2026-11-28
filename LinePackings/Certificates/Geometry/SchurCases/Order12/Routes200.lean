module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block200
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes200
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11822, .support (SupportBatch43.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok19 (by rfl) (by rfl))⟩,
  ⟨11823, .support (SupportBatch43.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok19 (by rfl) (by rfl))⟩,
  ⟨11824, .support (SupportBatch43.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok20 (by rfl) (by rfl))⟩,
  ⟨11826, .support (SupportBatch43.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok20 (by rfl) (by rfl))⟩,
  ⟨11827, .support (SupportBatch43.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok20 (by rfl) (by rfl))⟩,
  ⟨11828, .positive (stress1Chunk_sound StressBatch2.ok10 11828 (by decide))⟩,
  ⟨11829, .support (SupportBatch43.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok20 (by rfl) (by rfl))⟩,
  ⟨11830, .support (SupportBatch43.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok21 (by rfl) (by rfl))⟩,
  ⟨11831, .support (SupportBatch43.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok21 (by rfl) (by rfl))⟩,
  ⟨11832, .support (SupportBatch43.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok21 (by rfl) (by rfl))⟩,
  ⟨11833, .support (SupportBatch43.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok21 (by rfl) (by rfl))⟩,
  ⟨11834, .support (SupportBatch43.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok22 (by rfl) (by rfl))⟩,
  ⟨11835, .positive (stress1Chunk_sound StressBatch2.ok10 11835 (by decide))⟩,
  ⟨11836, .support (SupportBatch43.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok22 (by rfl) (by rfl))⟩,
  ⟨11837, .support (SupportBatch43.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok22 (by rfl) (by rfl))⟩,
  ⟨11838, .support (SupportBatch43.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok22 (by rfl) (by rfl))⟩,
  ⟨11839, .support (SupportBatch43.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok23 (by rfl) (by rfl))⟩,
  ⟨11840, .support (SupportBatch43.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok23 (by rfl) (by rfl))⟩,
  ⟨11841, .support (SupportBatch43.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok23 (by rfl) (by rfl))⟩,
  ⟨11842, .support (SupportBatch43.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok23 (by rfl) (by rfl))⟩,
  ⟨11843, .support (SupportBatch43.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok24 (by rfl) (by rfl))⟩,
  ⟨11844, .support (SupportBatch43.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok24 (by rfl) (by rfl))⟩,
  ⟨11845, .support (SupportBatch43.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok24 (by rfl) (by rfl))⟩,
  ⟨11846, .support (SupportBatch43.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok24 (by rfl) (by rfl))⟩,
  ⟨11847, .support (SupportBatch43.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok25 (by rfl) (by rfl))⟩,
  ⟨11848, .support (SupportBatch43.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok25 (by rfl) (by rfl))⟩,
  ⟨11849, .support (SupportBatch43.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok25 (by rfl) (by rfl))⟩,
  ⟨11850, .support (SupportBatch43.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok25 (by rfl) (by rfl))⟩,
  ⟨11851, .support (SupportBatch43.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok26 (by rfl) (by rfl))⟩,
  ⟨11854, .support (SupportBatch43.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok26 (by rfl) (by rfl))⟩,
  ⟨11855, .support (SupportBatch43.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok26 (by rfl) (by rfl))⟩,
  ⟨11856, .support (SupportBatch43.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok26 (by rfl) (by rfl))⟩,
  ⟨11858, .support (SupportBatch43.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok27 (by rfl) (by rfl))⟩,
  ⟨11859, .support (SupportBatch43.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok27 (by rfl) (by rfl))⟩,
  ⟨11860, .support (SupportBatch43.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok27 (by rfl) (by rfl))⟩,
  ⟨11861, .support (SupportBatch43.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok27 (by rfl) (by rfl))⟩,
  ⟨11862, .support (SupportBatch43.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok28 (by rfl) (by rfl))⟩,
  ⟨11863, .support (SupportBatch43.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block200.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block200.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes200
