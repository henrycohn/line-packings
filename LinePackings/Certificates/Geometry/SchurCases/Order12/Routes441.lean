module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block441
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch87

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes441
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26614, .support (SupportBatch87.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok4 (by rfl) (by rfl))⟩,
  ⟨26624, .support (SupportBatch87.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok5 (by rfl) (by rfl))⟩,
  ⟨26627, .support (SupportBatch87.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok5 (by rfl) (by rfl))⟩,
  ⟨26628, .support (SupportBatch87.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok5 (by rfl) (by rfl))⟩,
  ⟨26629, .support (SupportBatch87.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok5 (by rfl) (by rfl))⟩,
  ⟨26631, .support (SupportBatch87.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok6 (by rfl) (by rfl))⟩,
  ⟨26634, .support (SupportBatch87.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok6 (by rfl) (by rfl))⟩,
  ⟨26642, .support (SupportBatch87.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok7 (by rfl) (by rfl))⟩,
  ⟨26663, .support (SupportBatch87.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok8 (by rfl) (by rfl))⟩,
  ⟨26668, .support (SupportBatch87.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok9 (by rfl) (by rfl))⟩,
  ⟨26669, .support (SupportBatch87.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok9 (by rfl) (by rfl))⟩,
  ⟨26670, .support (SupportBatch87.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok9 (by rfl) (by rfl))⟩,
  ⟨26671, .support (SupportBatch87.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok9 (by rfl) (by rfl))⟩,
  ⟨26672, .support (SupportBatch87.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok10 (by rfl) (by rfl))⟩,
  ⟨26673, .support (SupportBatch87.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok10 (by rfl) (by rfl))⟩,
  ⟨26675, .support (SupportBatch87.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok10 (by rfl) (by rfl))⟩,
  ⟨26680, .support (SupportBatch87.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok10 (by rfl) (by rfl))⟩,
  ⟨26683, .support (SupportBatch87.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok11 (by rfl) (by rfl))⟩,
  ⟨26685, .support (SupportBatch87.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok11 (by rfl) (by rfl))⟩,
  ⟨26692, .support (SupportBatch87.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok11 (by rfl) (by rfl))⟩,
  ⟨26693, .support (SupportBatch87.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok11 (by rfl) (by rfl))⟩,
  ⟨26697, .support (SupportBatch87.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok12 (by rfl) (by rfl))⟩,
  ⟨26699, .support (SupportBatch87.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch87.ok12 (by rfl) (by rfl))⟩,
  ⟨26700, .support (SupportBatch87.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch87.ok12 (by rfl) (by rfl))⟩,
  ⟨26703, .support (SupportBatch87.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch87.ok12 (by rfl) (by rfl))⟩,
  ⟨26704, .support (SupportBatch87.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch87.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block441.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block441.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes441
