module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block398
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch78

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes398
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨22194, .support (SupportBatch78.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok8 (by rfl) (by rfl))⟩,
  ⟨22196, .support (SupportBatch78.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok9 (by rfl) (by rfl))⟩,
  ⟨22198, .support (SupportBatch78.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok9 (by rfl) (by rfl))⟩,
  ⟨22202, .support (SupportBatch78.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok9 (by rfl) (by rfl))⟩,
  ⟨22205, .support (SupportBatch78.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok9 (by rfl) (by rfl))⟩,
  ⟨22215, .support (SupportBatch78.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok10 (by rfl) (by rfl))⟩,
  ⟨22216, .support (SupportBatch78.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok10 (by rfl) (by rfl))⟩,
  ⟨22218, .support (SupportBatch78.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok10 (by rfl) (by rfl))⟩,
  ⟨22220, .support (SupportBatch78.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok10 (by rfl) (by rfl))⟩,
  ⟨22235, .support (SupportBatch78.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok11 (by rfl) (by rfl))⟩,
  ⟨22254, .support (SupportBatch78.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok11 (by rfl) (by rfl))⟩,
  ⟨22255, .support (SupportBatch78.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok11 (by rfl) (by rfl))⟩,
  ⟨22257, .support (SupportBatch78.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch78.ok11 (by rfl) (by rfl))⟩,
  ⟨22258, .support (SupportBatch78.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch78.ok12 (by rfl) (by rfl))⟩,
  ⟨22260, .support (SupportBatch78.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch78.ok12 (by rfl) (by rfl))⟩,
  ⟨22261, .support (SupportBatch78.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch78.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block398.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block398.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes398
