module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block167
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes167
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10248, .support (SupportBatch37.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok5 (by rfl) (by rfl))⟩,
  ⟨10249, .support (SupportBatch37.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok5 (by rfl) (by rfl))⟩,
  ⟨10250, .support (SupportBatch37.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok6 (by rfl) (by rfl))⟩,
  ⟨10251, .support (SupportBatch37.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok6 (by rfl) (by rfl))⟩,
  ⟨10252, .support (SupportBatch37.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok6 (by rfl) (by rfl))⟩,
  ⟨10253, .support (SupportBatch37.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok6 (by rfl) (by rfl))⟩,
  ⟨10254, .support (SupportBatch37.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok7 (by rfl) (by rfl))⟩,
  ⟨10256, .support (SupportBatch37.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok7 (by rfl) (by rfl))⟩,
  ⟨10257, .support (SupportBatch37.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok7 (by rfl) (by rfl))⟩,
  ⟨10258, .support (SupportBatch37.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok7 (by rfl) (by rfl))⟩,
  ⟨10259, .support (SupportBatch37.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok8 (by rfl) (by rfl))⟩,
  ⟨10261, .support (SupportBatch37.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok8 (by rfl) (by rfl))⟩,
  ⟨10265, .support (SupportBatch37.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok8 (by rfl) (by rfl))⟩,
  ⟨10266, .support (SupportBatch37.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok8 (by rfl) (by rfl))⟩,
  ⟨10267, .support (SupportBatch37.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok9 (by rfl) (by rfl))⟩,
  ⟨10269, .support (SupportBatch37.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok9 (by rfl) (by rfl))⟩,
  ⟨10270, .support (SupportBatch37.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok9 (by rfl) (by rfl))⟩,
  ⟨10271, .support (SupportBatch37.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok9 (by rfl) (by rfl))⟩,
  ⟨10273, .support (SupportBatch37.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok10 (by rfl) (by rfl))⟩,
  ⟨10274, .support (SupportBatch37.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok10 (by rfl) (by rfl))⟩,
  ⟨10275, .support (SupportBatch37.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok10 (by rfl) (by rfl))⟩,
  ⟨10276, .support (SupportBatch37.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok10 (by rfl) (by rfl))⟩,
  ⟨10277, .support (SupportBatch37.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok11 (by rfl) (by rfl))⟩,
  ⟨10278, .support (SupportBatch37.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok11 (by rfl) (by rfl))⟩,
  ⟨10279, .support (SupportBatch37.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block167.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block167.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes167
