module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block344
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch69

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes344
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19303, .support (SupportBatch69.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok9 (by rfl) (by rfl))⟩,
  ⟨19308, .support (SupportBatch69.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok10 (by rfl) (by rfl))⟩,
  ⟨19309, .support (SupportBatch69.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok11 (by rfl) (by rfl))⟩,
  ⟨19310, .support (SupportBatch69.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok11 (by rfl) (by rfl))⟩,
  ⟨19311, .support (SupportBatch69.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok11 (by rfl) (by rfl))⟩,
  ⟨19313, .support (SupportBatch69.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok11 (by rfl) (by rfl))⟩,
  ⟨19316, .support (SupportBatch69.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok12 (by rfl) (by rfl))⟩,
  ⟨19323, .support (SupportBatch69.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok13 (by rfl) (by rfl))⟩,
  ⟨19326, .support (SupportBatch69.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch69.ok13 (by rfl) (by rfl))⟩,
  ⟨19327, .support (SupportBatch69.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch69.ok13 (by rfl) (by rfl))⟩,
  ⟨19328, .support (SupportBatch69.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch69.ok14 (by rfl) (by rfl))⟩,
  ⟨19337, .support (SupportBatch69.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch69.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block344.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block344.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes344
