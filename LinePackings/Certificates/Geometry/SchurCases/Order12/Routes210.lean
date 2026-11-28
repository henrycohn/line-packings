module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block210
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes210
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12282, .support (SupportBatch45.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok18 (by rfl) (by rfl))⟩,
  ⟨12283, .support (SupportBatch45.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok18 (by rfl) (by rfl))⟩,
  ⟨12287, .support (SupportBatch45.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok19 (by rfl) (by rfl))⟩,
  ⟨12289, .support (SupportBatch45.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok19 (by rfl) (by rfl))⟩,
  ⟨12290, .support (SupportBatch45.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok20 (by rfl) (by rfl))⟩,
  ⟨12291, .support (SupportBatch45.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok20 (by rfl) (by rfl))⟩,
  ⟨12292, .support (SupportBatch45.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok20 (by rfl) (by rfl))⟩,
  ⟨12293, .support (SupportBatch45.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok20 (by rfl) (by rfl))⟩,
  ⟨12294, .support (SupportBatch45.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok21 (by rfl) (by rfl))⟩,
  ⟨12296, .positive (stress1Chunk_sound StressBatch2.ok11 12296 (by decide))⟩,
  ⟨12297, .support (SupportBatch45.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok21 (by rfl) (by rfl))⟩,
  ⟨12298, .support (SupportBatch45.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok21 (by rfl) (by rfl))⟩,
  ⟨12299, .support (SupportBatch45.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok21 (by rfl) (by rfl))⟩,
  ⟨12300, .support (SupportBatch45.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok22 (by rfl) (by rfl))⟩,
  ⟨12301, .support (SupportBatch45.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok22 (by rfl) (by rfl))⟩,
  ⟨12303, .support (SupportBatch45.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok22 (by rfl) (by rfl))⟩,
  ⟨12304, .support (SupportBatch45.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok22 (by rfl) (by rfl))⟩,
  ⟨12305, .support (SupportBatch45.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok23 (by rfl) (by rfl))⟩,
  ⟨12306, .support (SupportBatch45.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok23 (by rfl) (by rfl))⟩,
  ⟨12308, .support (SupportBatch45.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok23 (by rfl) (by rfl))⟩,
  ⟨12309, .support (SupportBatch45.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok23 (by rfl) (by rfl))⟩,
  ⟨12310, .support (SupportBatch45.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok24 (by rfl) (by rfl))⟩,
  ⟨12311, .support (SupportBatch45.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok24 (by rfl) (by rfl))⟩,
  ⟨12312, .positive (stress1Chunk_sound StressBatch2.ok11 12312 (by decide))⟩,
  ⟨12314, .positive (stress1Chunk_sound StressBatch2.ok11 12314 (by decide))⟩,
  ⟨12315, .support (SupportBatch45.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok24 (by rfl) (by rfl))⟩,
  ⟨12316, .support (SupportBatch45.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok25 (by rfl) (by rfl))⟩,
  ⟨12318, .support (SupportBatch45.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok25 (by rfl) (by rfl))⟩,
  ⟨12319, .support (SupportBatch45.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok25 (by rfl) (by rfl))⟩,
  ⟨12321, .support (SupportBatch45.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok25 (by rfl) (by rfl))⟩,
  ⟨12322, .support (SupportBatch45.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok26 (by rfl) (by rfl))⟩,
  ⟨12323, .support (SupportBatch45.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok26 (by rfl) (by rfl))⟩,
  ⟨12325, .support (SupportBatch45.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block210.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block210.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes210
