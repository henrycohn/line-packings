module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block152
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes152
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9591, .support (SupportBatch34.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok21 (by rfl) (by rfl))⟩,
  ⟨9592, .support (SupportBatch34.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok21 (by rfl) (by rfl))⟩,
  ⟨9593, .support (SupportBatch34.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok21 (by rfl) (by rfl))⟩,
  ⟨9594, .support (SupportBatch34.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok22 (by rfl) (by rfl))⟩,
  ⟨9595, .support (SupportBatch34.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok22 (by rfl) (by rfl))⟩,
  ⟨9596, .support (SupportBatch34.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok22 (by rfl) (by rfl))⟩,
  ⟨9597, .support (SupportBatch34.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok22 (by rfl) (by rfl))⟩,
  ⟨9598, .positive (stress1Chunk_sound StressBatch2.ok6 9598 (by decide))⟩,
  ⟨9599, .support (SupportBatch34.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok23 (by rfl) (by rfl))⟩,
  ⟨9600, .support (SupportBatch34.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok23 (by rfl) (by rfl))⟩,
  ⟨9601, .support (SupportBatch34.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok23 (by rfl) (by rfl))⟩,
  ⟨9602, .support (SupportBatch34.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok23 (by rfl) (by rfl))⟩,
  ⟨9603, .support (SupportBatch34.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok24 (by rfl) (by rfl))⟩,
  ⟨9604, .support (SupportBatch34.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok24 (by rfl) (by rfl))⟩,
  ⟨9605, .support (SupportBatch34.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok24 (by rfl) (by rfl))⟩,
  ⟨9606, .support (SupportBatch34.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok24 (by rfl) (by rfl))⟩,
  ⟨9613, .support (SupportBatch34.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok26 (by rfl) (by rfl))⟩,
  ⟨9614, .support (SupportBatch34.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok26 (by rfl) (by rfl))⟩,
  ⟨9615, .support (SupportBatch34.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok26 (by rfl) (by rfl))⟩,
  ⟨9616, .support (SupportBatch34.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok27 (by rfl) (by rfl))⟩,
  ⟨9618, .support (SupportBatch34.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok27 (by rfl) (by rfl))⟩,
  ⟨9620, .support (SupportBatch34.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok27 (by rfl) (by rfl))⟩,
  ⟨9621, .support (SupportBatch34.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok27 (by rfl) (by rfl))⟩,
  ⟨9622, .support (SupportBatch34.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok28 (by rfl) (by rfl))⟩,
  ⟨9624, .support (SupportBatch34.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok28 (by rfl) (by rfl))⟩,
  ⟨9625, .support (SupportBatch34.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok28 (by rfl) (by rfl))⟩,
  ⟨9632, .support (SupportBatch34.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block152.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block152.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes152
