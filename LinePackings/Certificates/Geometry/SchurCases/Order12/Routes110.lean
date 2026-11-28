module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block110
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch26

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes110
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7395, .support (SupportBatch26.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok18 (by rfl) (by rfl))⟩,
  ⟨7396, .support (SupportBatch26.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok19 (by rfl) (by rfl))⟩,
  ⟨7397, .support (SupportBatch26.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok19 (by rfl) (by rfl))⟩,
  ⟨7398, .support (SupportBatch26.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok19 (by rfl) (by rfl))⟩,
  ⟨7400, .support (SupportBatch26.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok19 (by rfl) (by rfl))⟩,
  ⟨7401, .support (SupportBatch26.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok20 (by rfl) (by rfl))⟩,
  ⟨7402, .support (SupportBatch26.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok20 (by rfl) (by rfl))⟩,
  ⟨7403, .support (SupportBatch26.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok20 (by rfl) (by rfl))⟩,
  ⟨7404, .support (SupportBatch26.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok20 (by rfl) (by rfl))⟩,
  ⟨7405, .support (SupportBatch26.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok21 (by rfl) (by rfl))⟩,
  ⟨7406, .support (SupportBatch26.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok21 (by rfl) (by rfl))⟩,
  ⟨7407, .support (SupportBatch26.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok21 (by rfl) (by rfl))⟩,
  ⟨7410, .support (SupportBatch26.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok21 (by rfl) (by rfl))⟩,
  ⟨7411, .support (SupportBatch26.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok22 (by rfl) (by rfl))⟩,
  ⟨7412, .support (SupportBatch26.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok22 (by rfl) (by rfl))⟩,
  ⟨7413, .support (SupportBatch26.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok22 (by rfl) (by rfl))⟩,
  ⟨7414, .support (SupportBatch26.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok22 (by rfl) (by rfl))⟩,
  ⟨7415, .support (SupportBatch26.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok23 (by rfl) (by rfl))⟩,
  ⟨7416, .support (SupportBatch26.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok23 (by rfl) (by rfl))⟩,
  ⟨7417, .support (SupportBatch26.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok23 (by rfl) (by rfl))⟩,
  ⟨7419, .support (SupportBatch26.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok23 (by rfl) (by rfl))⟩,
  ⟨7420, .support (SupportBatch26.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok24 (by rfl) (by rfl))⟩,
  ⟨7421, .positive (stress1Chunk_sound StressBatch1.ok13 7421 (by decide))⟩,
  ⟨7422, .support (SupportBatch26.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok24 (by rfl) (by rfl))⟩,
  ⟨7423, .support (SupportBatch26.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok24 (by rfl) (by rfl))⟩,
  ⟨7424, .support (SupportBatch26.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok24 (by rfl) (by rfl))⟩,
  ⟨7425, .support (SupportBatch26.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok25 (by rfl) (by rfl))⟩,
  ⟨7426, .support (SupportBatch26.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok25 (by rfl) (by rfl))⟩,
  ⟨7428, .support (SupportBatch26.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok25 (by rfl) (by rfl))⟩,
  ⟨7429, .support (SupportBatch26.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok25 (by rfl) (by rfl))⟩,
  ⟨7430, .support (SupportBatch26.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok26 (by rfl) (by rfl))⟩,
  ⟨7431, .support (SupportBatch26.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok26 (by rfl) (by rfl))⟩,
  ⟨7432, .support (SupportBatch26.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok26 (by rfl) (by rfl))⟩,
  ⟨7433, .positive (stress1Chunk_sound StressBatch1.ok13 7433 (by decide))⟩,
  ⟨7434, .support (SupportBatch26.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok26 (by rfl) (by rfl))⟩,
  ⟨7435, .support (SupportBatch26.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok27 (by rfl) (by rfl))⟩,
  ⟨7436, .support (SupportBatch26.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok27 (by rfl) (by rfl))⟩,
  ⟨7437, .support (SupportBatch26.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok27 (by rfl) (by rfl))⟩,
  ⟨7438, .support (SupportBatch26.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok27 (by rfl) (by rfl))⟩,
  ⟨7439, .support (SupportBatch26.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok28 (by rfl) (by rfl))⟩,
  ⟨7440, .positive (stress1Chunk_sound StressBatch1.ok13 7440 (by decide))⟩,
  ⟨7441, .support (SupportBatch26.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok28 (by rfl) (by rfl))⟩,
  ⟨7442, .support (SupportBatch26.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok28 (by rfl) (by rfl))⟩,
  ⟨7443, .support (SupportBatch26.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok28 (by rfl) (by rfl))⟩,
  ⟨7444, .support (SupportBatch26.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block110.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block110.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes110
