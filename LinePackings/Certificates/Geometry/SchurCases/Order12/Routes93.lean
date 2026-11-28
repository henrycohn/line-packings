module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block93
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes93
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6118, .support (SupportBatch22.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok6 (by rfl) (by rfl))⟩,
  ⟨6119, .support (SupportBatch22.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok6 (by rfl) (by rfl))⟩,
  ⟨6120, .support (SupportBatch22.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok6 (by rfl) (by rfl))⟩,
  ⟨6121, .support (SupportBatch22.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok6 (by rfl) (by rfl))⟩,
  ⟨6122, .support (SupportBatch22.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok7 (by rfl) (by rfl))⟩,
  ⟨6123, .support (SupportBatch22.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok7 (by rfl) (by rfl))⟩,
  ⟨6125, .support (SupportBatch22.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok7 (by rfl) (by rfl))⟩,
  ⟨6127, .support (SupportBatch22.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok8 (by rfl) (by rfl))⟩,
  ⟨6131, .support (SupportBatch22.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok8 (by rfl) (by rfl))⟩,
  ⟨6132, .support (SupportBatch22.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok8 (by rfl) (by rfl))⟩,
  ⟨6133, .support (SupportBatch22.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok8 (by rfl) (by rfl))⟩,
  ⟨6134, .support (SupportBatch22.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok9 (by rfl) (by rfl))⟩,
  ⟨6136, .support (SupportBatch22.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok9 (by rfl) (by rfl))⟩,
  ⟨6137, .support (SupportBatch22.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok9 (by rfl) (by rfl))⟩,
  ⟨6138, .support (SupportBatch22.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok9 (by rfl) (by rfl))⟩,
  ⟨6140, .support (SupportBatch22.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok10 (by rfl) (by rfl))⟩,
  ⟨6141, .support (SupportBatch22.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok10 (by rfl) (by rfl))⟩,
  ⟨6142, .support (SupportBatch22.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok10 (by rfl) (by rfl))⟩,
  ⟨6144, .support (SupportBatch22.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok10 (by rfl) (by rfl))⟩,
  ⟨6148, .support (SupportBatch22.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok11 (by rfl) (by rfl))⟩,
  ⟨6150, .support (SupportBatch22.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok11 (by rfl) (by rfl))⟩,
  ⟨6152, .support (SupportBatch22.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok11 (by rfl) (by rfl))⟩,
  ⟨6154, .support (SupportBatch22.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok11 (by rfl) (by rfl))⟩,
  ⟨6156, .support (SupportBatch22.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok12 (by rfl) (by rfl))⟩,
  ⟨6157, .support (SupportBatch22.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok12 (by rfl) (by rfl))⟩,
  ⟨6159, .support (SupportBatch22.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok12 (by rfl) (by rfl))⟩,
  ⟨6160, .support (SupportBatch22.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok12 (by rfl) (by rfl))⟩,
  ⟨6161, .support (SupportBatch22.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok13 (by rfl) (by rfl))⟩,
  ⟨6162, .support (SupportBatch22.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok13 (by rfl) (by rfl))⟩,
  ⟨6163, .support (SupportBatch22.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok13 (by rfl) (by rfl))⟩,
  ⟨6165, .support (SupportBatch22.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok14 (by rfl) (by rfl))⟩,
  ⟨6166, .support (SupportBatch22.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block93.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block93.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes93
