module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block127
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch30

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes127
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8587, .support (SupportBatch30.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok19 (by rfl) (by rfl))⟩,
  ⟨8592, .support (SupportBatch30.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok20 (by rfl) (by rfl))⟩,
  ⟨8593, .support (SupportBatch30.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok20 (by rfl) (by rfl))⟩,
  ⟨8594, .support (SupportBatch30.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok20 (by rfl) (by rfl))⟩,
  ⟨8595, .support (SupportBatch30.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok20 (by rfl) (by rfl))⟩,
  ⟨8596, .support (SupportBatch30.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok21 (by rfl) (by rfl))⟩,
  ⟨8597, .positive (stress1Chunk_sound StressBatch2.ok4 8597 (by decide))⟩,
  ⟨8598, .support (SupportBatch30.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok21 (by rfl) (by rfl))⟩,
  ⟨8599, .support (SupportBatch30.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok21 (by rfl) (by rfl))⟩,
  ⟨8600, .support (SupportBatch30.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok21 (by rfl) (by rfl))⟩,
  ⟨8601, .support (SupportBatch30.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok22 (by rfl) (by rfl))⟩,
  ⟨8602, .support (SupportBatch30.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok22 (by rfl) (by rfl))⟩,
  ⟨8603, .support (SupportBatch30.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok22 (by rfl) (by rfl))⟩,
  ⟨8604, .support (SupportBatch30.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok22 (by rfl) (by rfl))⟩,
  ⟨8605, .support (SupportBatch30.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok23 (by rfl) (by rfl))⟩,
  ⟨8606, .support (SupportBatch30.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok23 (by rfl) (by rfl))⟩,
  ⟨8607, .support (SupportBatch30.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok23 (by rfl) (by rfl))⟩,
  ⟨8608, .support (SupportBatch30.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok23 (by rfl) (by rfl))⟩,
  ⟨8609, .support (SupportBatch30.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok24 (by rfl) (by rfl))⟩,
  ⟨8610, .support (SupportBatch30.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok24 (by rfl) (by rfl))⟩,
  ⟨8611, .support (SupportBatch30.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok24 (by rfl) (by rfl))⟩,
  ⟨8613, .support (SupportBatch30.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok24 (by rfl) (by rfl))⟩,
  ⟨8614, .support (SupportBatch30.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok25 (by rfl) (by rfl))⟩,
  ⟨8615, .support (SupportBatch30.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok25 (by rfl) (by rfl))⟩,
  ⟨8616, .support (SupportBatch30.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok25 (by rfl) (by rfl))⟩,
  ⟨8617, .support (SupportBatch30.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok25 (by rfl) (by rfl))⟩,
  ⟨8618, .support (SupportBatch30.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok26 (by rfl) (by rfl))⟩,
  ⟨8619, .support (SupportBatch30.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok26 (by rfl) (by rfl))⟩,
  ⟨8620, .positive (stress1Chunk_sound StressBatch2.ok4 8620 (by decide))⟩,
  ⟨8621, .support (SupportBatch30.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok26 (by rfl) (by rfl))⟩,
  ⟨8622, .support (SupportBatch30.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok26 (by rfl) (by rfl))⟩,
  ⟨8623, .support (SupportBatch30.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok27 (by rfl) (by rfl))⟩,
  ⟨8624, .support (SupportBatch30.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok27 (by rfl) (by rfl))⟩,
  ⟨8625, .support (SupportBatch30.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok27 (by rfl) (by rfl))⟩,
  ⟨8626, .support (SupportBatch30.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok27 (by rfl) (by rfl))⟩,
  ⟨8627, .support (SupportBatch30.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok28 (by rfl) (by rfl))⟩,
  ⟨8628, .support (SupportBatch30.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok28 (by rfl) (by rfl))⟩,
  ⟨8629, .support (SupportBatch30.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok28 (by rfl) (by rfl))⟩,
  ⟨8630, .support (SupportBatch30.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok28 (by rfl) (by rfl))⟩,
  ⟨8631, .support (SupportBatch30.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok29 (by rfl) (by rfl))⟩,
  ⟨8632, .support (SupportBatch30.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block127.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block127.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes127
