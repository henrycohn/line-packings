module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block92
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch1
public import LinePackings.Certificates.Cases.Order10.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes92
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨12736, .support (SupportBatch10.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨12737, .support (SupportBatch10.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨12738, .positive (stress1Chunk_sound StressBatch1.ok1 12738 (by decide))⟩,
  ⟨12740, .support (SupportBatch10.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨12742, .positive (stress1Chunk_sound StressBatch1.ok1 12742 (by decide))⟩,
  ⟨12744, .support (SupportBatch10.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨12746, .support (SupportBatch10.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨12747, .support (SupportBatch10.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨12749, .positive (stress1Chunk_sound StressBatch1.ok1 12749 (by decide))⟩,
  ⟨12750, .positive (stress1Chunk_sound StressBatch1.ok1 12750 (by decide))⟩,
  ⟨12751, .support (SupportBatch10.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨12753, .support (SupportBatch10.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨12754, .support (SupportBatch10.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨12755, .support (SupportBatch10.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨12759, .support (SupportBatch10.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨12778, .support (SupportBatch10.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨12781, .support (SupportBatch10.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨12783, .positive (stress1Chunk_sound StressBatch1.ok1 12783 (by decide))⟩,
  ⟨12784, .support (SupportBatch10.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨12785, .support (SupportBatch10.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨12786, .positive (stress1Chunk_sound StressBatch1.ok1 12786 (by decide))⟩,
  ⟨12787, .support (SupportBatch10.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨12788, .support (SupportBatch10.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨12790, .support (SupportBatch10.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨12791, .support (SupportBatch10.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨12792, .support (SupportBatch10.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨12793, .support (SupportBatch10.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨12795, .positive (stress1Chunk_sound StressBatch1.ok1 12795 (by decide))⟩,
  ⟨12796, .support (SupportBatch10.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨12798, .support (SupportBatch10.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨12799, .support (SupportBatch10.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨12800, .support (SupportBatch10.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨12807, .positive (stress1Chunk_sound StressBatch1.ok1 12807 (by decide))⟩,
  ⟨12819, .support (SupportBatch10.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨12821, .support (SupportBatch10.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block92.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block92.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes92
