module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block139
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes139
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9080, .support (SupportBatch32.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok21 (by rfl) (by rfl))⟩,
  ⟨9081, .support (SupportBatch32.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok21 (by rfl) (by rfl))⟩,
  ⟨9083, .support (SupportBatch32.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok21 (by rfl) (by rfl))⟩,
  ⟨9084, .support (SupportBatch32.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok22 (by rfl) (by rfl))⟩,
  ⟨9085, .support (SupportBatch32.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok22 (by rfl) (by rfl))⟩,
  ⟨9086, .support (SupportBatch32.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok22 (by rfl) (by rfl))⟩,
  ⟨9087, .support (SupportBatch32.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok22 (by rfl) (by rfl))⟩,
  ⟨9088, .support (SupportBatch32.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok23 (by rfl) (by rfl))⟩,
  ⟨9089, .support (SupportBatch32.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok23 (by rfl) (by rfl))⟩,
  ⟨9090, .support (SupportBatch32.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok23 (by rfl) (by rfl))⟩,
  ⟨9092, .support (SupportBatch32.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok23 (by rfl) (by rfl))⟩,
  ⟨9093, .support (SupportBatch32.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok24 (by rfl) (by rfl))⟩,
  ⟨9094, .support (SupportBatch32.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok24 (by rfl) (by rfl))⟩,
  ⟨9095, .support (SupportBatch32.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok24 (by rfl) (by rfl))⟩,
  ⟨9096, .support (SupportBatch32.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok24 (by rfl) (by rfl))⟩,
  ⟨9097, .support (SupportBatch32.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok25 (by rfl) (by rfl))⟩,
  ⟨9098, .support (SupportBatch32.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok25 (by rfl) (by rfl))⟩,
  ⟨9099, .support (SupportBatch32.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok25 (by rfl) (by rfl))⟩,
  ⟨9100, .positive (stress1Chunk_sound StressBatch2.ok5 9100 (by decide))⟩,
  ⟨9101, .support (SupportBatch32.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok25 (by rfl) (by rfl))⟩,
  ⟨9102, .support (SupportBatch32.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok26 (by rfl) (by rfl))⟩,
  ⟨9103, .support (SupportBatch32.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok26 (by rfl) (by rfl))⟩,
  ⟨9104, .support (SupportBatch32.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok26 (by rfl) (by rfl))⟩,
  ⟨9105, .support (SupportBatch32.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok26 (by rfl) (by rfl))⟩,
  ⟨9106, .support (SupportBatch32.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok27 (by rfl) (by rfl))⟩,
  ⟨9107, .support (SupportBatch32.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok27 (by rfl) (by rfl))⟩,
  ⟨9108, .support (SupportBatch32.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok27 (by rfl) (by rfl))⟩,
  ⟨9109, .support (SupportBatch32.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok27 (by rfl) (by rfl))⟩,
  ⟨9110, .support (SupportBatch32.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok28 (by rfl) (by rfl))⟩,
  ⟨9111, .support (SupportBatch32.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok28 (by rfl) (by rfl))⟩,
  ⟨9112, .support (SupportBatch32.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok28 (by rfl) (by rfl))⟩,
  ⟨9114, .support (SupportBatch32.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok28 (by rfl) (by rfl))⟩,
  ⟨9115, .support (SupportBatch32.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok29 (by rfl) (by rfl))⟩,
  ⟨9116, .support (SupportBatch32.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block139.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block139.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes139
