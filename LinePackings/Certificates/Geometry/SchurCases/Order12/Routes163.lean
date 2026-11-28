module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block163
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes163
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10082, .support (SupportBatch36.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok20 (by rfl) (by rfl))⟩,
  ⟨10083, .support (SupportBatch36.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok20 (by rfl) (by rfl))⟩,
  ⟨10084, .support (SupportBatch36.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok20 (by rfl) (by rfl))⟩,
  ⟨10086, .support (SupportBatch36.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok21 (by rfl) (by rfl))⟩,
  ⟨10087, .support (SupportBatch36.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok21 (by rfl) (by rfl))⟩,
  ⟨10088, .support (SupportBatch36.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok21 (by rfl) (by rfl))⟩,
  ⟨10089, .support (SupportBatch36.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok21 (by rfl) (by rfl))⟩,
  ⟨10090, .support (SupportBatch36.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok22 (by rfl) (by rfl))⟩,
  ⟨10091, .support (SupportBatch36.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok22 (by rfl) (by rfl))⟩,
  ⟨10092, .support (SupportBatch36.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok22 (by rfl) (by rfl))⟩,
  ⟨10093, .support (SupportBatch36.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok22 (by rfl) (by rfl))⟩,
  ⟨10095, .support (SupportBatch36.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok23 (by rfl) (by rfl))⟩,
  ⟨10097, .support (SupportBatch36.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok23 (by rfl) (by rfl))⟩,
  ⟨10098, .support (SupportBatch36.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok23 (by rfl) (by rfl))⟩,
  ⟨10100, .support (SupportBatch36.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok23 (by rfl) (by rfl))⟩,
  ⟨10101, .support (SupportBatch36.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok24 (by rfl) (by rfl))⟩,
  ⟨10102, .support (SupportBatch36.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok24 (by rfl) (by rfl))⟩,
  ⟨10103, .positive (stress1Chunk_sound StressBatch2.ok6 10103 (by decide))⟩,
  ⟨10104, .support (SupportBatch36.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok24 (by rfl) (by rfl))⟩,
  ⟨10105, .support (SupportBatch36.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok24 (by rfl) (by rfl))⟩,
  ⟨10108, .support (SupportBatch36.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok25 (by rfl) (by rfl))⟩,
  ⟨10109, .support (SupportBatch36.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok25 (by rfl) (by rfl))⟩,
  ⟨10110, .support (SupportBatch36.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok26 (by rfl) (by rfl))⟩,
  ⟨10111, .support (SupportBatch36.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok26 (by rfl) (by rfl))⟩,
  ⟨10112, .support (SupportBatch36.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok26 (by rfl) (by rfl))⟩,
  ⟨10113, .support (SupportBatch36.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok26 (by rfl) (by rfl))⟩,
  ⟨10114, .support (SupportBatch36.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok27 (by rfl) (by rfl))⟩,
  ⟨10115, .support (SupportBatch36.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok27 (by rfl) (by rfl))⟩,
  ⟨10117, .support (SupportBatch36.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok27 (by rfl) (by rfl))⟩,
  ⟨10118, .support (SupportBatch36.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok27 (by rfl) (by rfl))⟩,
  ⟨10119, .support (SupportBatch36.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok28 (by rfl) (by rfl))⟩,
  ⟨10120, .support (SupportBatch36.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok28 (by rfl) (by rfl))⟩,
  ⟨10121, .positive (stress1Chunk_sound StressBatch2.ok6 10121 (by decide))⟩,
  ⟨10122, .support (SupportBatch36.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok28 (by rfl) (by rfl))⟩,
  ⟨10123, .support (SupportBatch36.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok28 (by rfl) (by rfl))⟩,
  ⟨10124, .support (SupportBatch36.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block163.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block163.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes163
