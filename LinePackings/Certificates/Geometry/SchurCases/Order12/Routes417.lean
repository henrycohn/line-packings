module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block417
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch82

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes417
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23428, .support (SupportBatch82.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok1 (by rfl) (by rfl))⟩,
  ⟨23430, .support (SupportBatch82.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok1 (by rfl) (by rfl))⟩,
  ⟨23435, .support (SupportBatch82.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok1 (by rfl) (by rfl))⟩,
  ⟨23475, .support (SupportBatch82.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok2 (by rfl) (by rfl))⟩,
  ⟨23477, .support (SupportBatch82.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok2 (by rfl) (by rfl))⟩,
  ⟨23480, .support (SupportBatch82.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok3 (by rfl) (by rfl))⟩,
  ⟨23490, .support (SupportBatch82.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok3 (by rfl) (by rfl))⟩,
  ⟨23494, .support (SupportBatch82.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok3 (by rfl) (by rfl))⟩,
  ⟨23517, .support (SupportBatch82.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok3 (by rfl) (by rfl))⟩,
  ⟨23565, .support (SupportBatch82.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok4 (by rfl) (by rfl))⟩,
  ⟨23567, .support (SupportBatch82.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok4 (by rfl) (by rfl))⟩,
  ⟨23568, .support (SupportBatch82.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch82.ok4 (by rfl) (by rfl))⟩,
  ⟨23572, .support (SupportBatch82.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch82.ok5 (by rfl) (by rfl))⟩,
  ⟨23588, .support (SupportBatch82.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok5 (by rfl) (by rfl))⟩,
  ⟨23602, .support (SupportBatch82.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch82.ok8 (by rfl) (by rfl))⟩,
  ⟨23604, .support (SupportBatch82.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch82.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block417.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block417.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes417
