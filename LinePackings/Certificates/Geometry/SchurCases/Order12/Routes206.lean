module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block206
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes206
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12072, .support (SupportBatch44.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok23 (by rfl) (by rfl))⟩,
  ⟨12073, .support (SupportBatch44.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok23 (by rfl) (by rfl))⟩,
  ⟨12074, .support (SupportBatch44.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok24 (by rfl) (by rfl))⟩,
  ⟨12075, .support (SupportBatch44.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok24 (by rfl) (by rfl))⟩,
  ⟨12079, .support (SupportBatch44.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok25 (by rfl) (by rfl))⟩,
  ⟨12080, .support (SupportBatch44.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok25 (by rfl) (by rfl))⟩,
  ⟨12083, .positive (stress1Chunk_sound StressBatch2.ok10 12083 (by decide))⟩,
  ⟨12084, .support (SupportBatch44.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok26 (by rfl) (by rfl))⟩,
  ⟨12085, .support (SupportBatch44.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok26 (by rfl) (by rfl))⟩,
  ⟨12086, .support (SupportBatch44.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok26 (by rfl) (by rfl))⟩,
  ⟨12087, .support (SupportBatch44.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok27 (by rfl) (by rfl))⟩,
  ⟨12088, .support (SupportBatch44.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok27 (by rfl) (by rfl))⟩,
  ⟨12089, .support (SupportBatch44.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok27 (by rfl) (by rfl))⟩,
  ⟨12090, .support (SupportBatch44.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok27 (by rfl) (by rfl))⟩,
  ⟨12091, .support (SupportBatch44.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok28 (by rfl) (by rfl))⟩,
  ⟨12092, .support (SupportBatch44.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok28 (by rfl) (by rfl))⟩,
  ⟨12093, .support (SupportBatch44.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok28 (by rfl) (by rfl))⟩,
  ⟨12094, .support (SupportBatch44.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok28 (by rfl) (by rfl))⟩,
  ⟨12096, .positive (stress1Chunk_sound StressBatch2.ok10 12096 (by decide))⟩,
  ⟨12097, .support (SupportBatch44.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok29 (by rfl) (by rfl))⟩,
  ⟨12098, .positive (stress1Chunk_sound StressBatch2.ok10 12098 (by decide))⟩,
  ⟨12100, .support (SupportBatch44.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok29 (by rfl) (by rfl))⟩,
  ⟨12101, .support (SupportBatch44.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok29 (by rfl) (by rfl))⟩,
  ⟨12102, .support (SupportBatch44.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok30 (by rfl) (by rfl))⟩,
  ⟨12103, .support (SupportBatch44.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok30 (by rfl) (by rfl))⟩,
  ⟨12104, .support (SupportBatch44.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok30 (by rfl) (by rfl))⟩,
  ⟨12108, .support (SupportBatch44.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok31 (by rfl) (by rfl))⟩,
  ⟨12110, .support (SupportBatch44.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok31 (by rfl) (by rfl))⟩,
  ⟨12111, .positive (stress1Chunk_sound StressBatch2.ok10 12111 (by decide))⟩,
  ⟨12113, .support (SupportBatch44.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok32 (by rfl) (by rfl))⟩,
  ⟨12114, .support (SupportBatch44.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok32 (by rfl) (by rfl))⟩,
  ⟨12115, .support (SupportBatch44.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok32 (by rfl) (by rfl))⟩,
  ⟨12118, .support (SupportBatch44.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok33 (by rfl) (by rfl))⟩,
  ⟨12119, .support (SupportBatch44.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok33 (by rfl) (by rfl))⟩,
  ⟨12120, .support (SupportBatch44.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok33 (by rfl) (by rfl))⟩,
  ⟨12121, .support (SupportBatch44.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok33 (by rfl) (by rfl))⟩,
  ⟨12122, .support (SupportBatch44.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok34 (by rfl) (by rfl))⟩,
  ⟨12124, .support (SupportBatch44.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok34 (by rfl) (by rfl))⟩,
  ⟨12125, .support (SupportBatch44.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok34 (by rfl) (by rfl))⟩,
  ⟨12126, .support (SupportBatch44.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok34 (by rfl) (by rfl))⟩,
  ⟨12127, .support (SupportBatch44.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok35 (by rfl) (by rfl))⟩,
  ⟨12130, .positive (stress1Chunk_sound StressBatch2.ok11 12130 (by decide))⟩,
  ⟨12136, .support (SupportBatch44.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok36 (by rfl) (by rfl))⟩,
  ⟨12137, .positive (stress1Chunk_sound StressBatch2.ok11 12137 (by decide))⟩,
  ⟨12139, .support (SupportBatch44.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok37 (by rfl) (by rfl))⟩,
  ⟨12140, .support (SupportBatch44.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok37 (by rfl) (by rfl))⟩,
  ⟨12141, .support (SupportBatch44.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok37 (by rfl) (by rfl))⟩,
  ⟨12142, .support (SupportBatch44.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block206.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block206.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes206
