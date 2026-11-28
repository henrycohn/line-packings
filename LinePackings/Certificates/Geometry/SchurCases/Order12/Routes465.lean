module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block465
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch92

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes465
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨29663, .support (SupportBatch92.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok16 (by rfl) (by rfl))⟩,
  ⟨29729, .support (SupportBatch92.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok18 (by rfl) (by rfl))⟩,
  ⟨29730, .support (SupportBatch92.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok18 (by rfl) (by rfl))⟩,
  ⟨29736, .support (SupportBatch92.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok19 (by rfl) (by rfl))⟩,
  ⟨29768, .support (SupportBatch92.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok19 (by rfl) (by rfl))⟩,
  ⟨29769, .support (SupportBatch92.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok19 (by rfl) (by rfl))⟩,
  ⟨29770, .support (SupportBatch92.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok19 (by rfl) (by rfl))⟩,
  ⟨29799, .support (SupportBatch92.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok20 (by rfl) (by rfl))⟩,
  ⟨29837, .support (SupportBatch92.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok21 (by rfl) (by rfl))⟩,
  ⟨29958, .support (SupportBatch92.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok21 (by rfl) (by rfl))⟩,
  ⟨29963, .support (SupportBatch92.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok21 (by rfl) (by rfl))⟩,
  ⟨30005, .support (SupportBatch92.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok22 (by rfl) (by rfl))⟩,
  ⟨30042, .support (SupportBatch92.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok22 (by rfl) (by rfl))⟩,
  ⟨30084, .positive (stress1Chunk_sound StressBatch2.ok12 30084 (by decide))⟩,
  ⟨30085, .positive (stress1Chunk_sound StressBatch2.ok12 30085 (by decide))⟩,
  ⟨30086, .support (SupportBatch92.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok22 (by rfl) (by rfl))⟩,
  ⟨30087, .support (SupportBatch92.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok23 (by rfl) (by rfl))⟩,
  ⟨30088, .support (SupportBatch92.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok23 (by rfl) (by rfl))⟩,
  ⟨30091, .support (SupportBatch92.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok23 (by rfl) (by rfl))⟩,
  ⟨30092, .positive (stress1Chunk_sound StressBatch2.ok12 30092 (by decide))⟩,
  ⟨30093, .positive (stress1Chunk_sound StressBatch2.ok12 30093 (by decide))⟩,
  ⟨30094, .positive (stress1Chunk_sound StressBatch2.ok13 30094 (by decide))⟩,
  ⟨30095, .support (SupportBatch92.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok23 (by rfl) (by rfl))⟩,
  ⟨30096, .support (SupportBatch92.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok24 (by rfl) (by rfl))⟩,
  ⟨30098, .positive (stress1Chunk_sound StressBatch2.ok13 30098 (by decide))⟩,
  ⟨30099, .positive (stress1Chunk_sound StressBatch2.ok13 30099 (by decide))⟩,
  ⟨30100, .positive (stress1Chunk_sound StressBatch2.ok13 30100 (by decide))⟩,
  ⟨30101, .positive (stress1Chunk_sound StressBatch2.ok13 30101 (by decide))⟩,
  ⟨30102, .positive (stress1Chunk_sound StressBatch2.ok13 30102 (by decide))⟩,
  ⟨30103, .support (SupportBatch92.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok24 (by rfl) (by rfl))⟩,
  ⟨30104, .positive (stress1Chunk_sound StressBatch2.ok13 30104 (by decide))⟩,
  ⟨30105, .support (SupportBatch92.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok24 (by rfl) (by rfl))⟩,
  ⟨30106, .positive (stress1Chunk_sound StressBatch2.ok13 30106 (by decide))⟩,
  ⟨30107, .support (SupportBatch92.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok24 (by rfl) (by rfl))⟩,
  ⟨30108, .positive (stress1Chunk_sound StressBatch2.ok13 30108 (by decide))⟩,
  ⟨30109, .positive (stress1Chunk_sound StressBatch2.ok13 30109 (by decide))⟩,
  ⟨30110, .support (SupportBatch92.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok25 (by rfl) (by rfl))⟩,
  ⟨30111, .positive (stress1Chunk_sound StressBatch2.ok13 30111 (by decide))⟩,
  ⟨30112, .support (SupportBatch92.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok25 (by rfl) (by rfl))⟩,
  ⟨30114, .support (SupportBatch92.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok25 (by rfl) (by rfl))⟩,
  ⟨30115, .positive (stress1Chunk_sound StressBatch2.ok13 30115 (by decide))⟩,
  ⟨30116, .support (SupportBatch92.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok26 (by rfl) (by rfl))⟩,
  ⟨30117, .support (SupportBatch92.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok26 (by rfl) (by rfl))⟩,
  ⟨30119, .support (SupportBatch92.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok26 (by rfl) (by rfl))⟩,
  ⟨30120, .positive (stress1Chunk_sound StressBatch2.ok13 30120 (by decide))⟩,
  ⟨30121, .support (SupportBatch92.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok27 (by rfl) (by rfl))⟩,
  ⟨30122, .positive (stress1Chunk_sound StressBatch2.ok13 30122 (by decide))⟩,
  ⟨30123, .positive (stress1Chunk_sound StressBatch2.ok13 30123 (by decide))⟩,
  ⟨30125, .positive (stress1Chunk_sound StressBatch2.ok13 30125 (by decide))⟩,
  ⟨30126, .support (SupportBatch92.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok27 (by rfl) (by rfl))⟩,
  ⟨30127, .support (SupportBatch92.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok27 (by rfl) (by rfl))⟩,
  ⟨30128, .positive (stress1Chunk_sound StressBatch2.ok13 30128 (by decide))⟩,
  ⟨30130, .positive (stress1Chunk_sound StressBatch2.ok13 30130 (by decide))⟩,
  ⟨30131, .positive (stress1Chunk_sound StressBatch2.ok13 30131 (by decide))⟩]

theorem accepted : ∀ r ∈ Block465.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block465.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes465
