module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block412
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch81

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes412
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨23090, .support (SupportBatch81.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok1 (by rfl) (by rfl))⟩,
  ⟨23092, .support (SupportBatch81.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok1 (by rfl) (by rfl))⟩,
  ⟨23103, .support (SupportBatch81.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok2 (by rfl) (by rfl))⟩,
  ⟨23126, .support (SupportBatch81.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok4 (by rfl) (by rfl))⟩,
  ⟨23128, .support (SupportBatch81.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok4 (by rfl) (by rfl))⟩,
  ⟨23132, .support (SupportBatch81.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok4 (by rfl) (by rfl))⟩,
  ⟨23136, .support (SupportBatch81.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok5 (by rfl) (by rfl))⟩,
  ⟨23146, .support (SupportBatch81.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok5 (by rfl) (by rfl))⟩,
  ⟨23154, .support (SupportBatch81.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok6 (by rfl) (by rfl))⟩,
  ⟨23164, .support (SupportBatch81.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok6 (by rfl) (by rfl))⟩,
  ⟨23166, .support (SupportBatch81.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok7 (by rfl) (by rfl))⟩,
  ⟨23169, .support (SupportBatch81.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok7 (by rfl) (by rfl))⟩,
  ⟨23171, .support (SupportBatch81.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok7 (by rfl) (by rfl))⟩,
  ⟨23172, .support (SupportBatch81.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch81.ok7 (by rfl) (by rfl))⟩,
  ⟨23173, .support (SupportBatch81.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch81.ok8 (by rfl) (by rfl))⟩,
  ⟨23174, .support (SupportBatch81.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch81.ok8 (by rfl) (by rfl))⟩,
  ⟨23177, .support (SupportBatch81.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch81.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block412.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block412.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes412
