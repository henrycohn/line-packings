module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block427
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch84

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes427
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨24898, .support (SupportBatch84.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok1 (by rfl) (by rfl))⟩,
  ⟨24941, .support (SupportBatch84.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok4 (by rfl) (by rfl))⟩,
  ⟨24955, .support (SupportBatch84.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok4 (by rfl) (by rfl))⟩,
  ⟨24980, .support (SupportBatch84.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok5 (by rfl) (by rfl))⟩,
  ⟨24985, .support (SupportBatch84.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok6 (by rfl) (by rfl))⟩,
  ⟨24987, .support (SupportBatch84.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok6 (by rfl) (by rfl))⟩,
  ⟨24997, .support (SupportBatch84.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok7 (by rfl) (by rfl))⟩,
  ⟨25000, .support (SupportBatch84.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok7 (by rfl) (by rfl))⟩,
  ⟨25004, .support (SupportBatch84.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok7 (by rfl) (by rfl))⟩,
  ⟨25009, .support (SupportBatch84.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok7 (by rfl) (by rfl))⟩,
  ⟨25019, .support (SupportBatch84.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok8 (by rfl) (by rfl))⟩,
  ⟨25020, .support (SupportBatch84.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok8 (by rfl) (by rfl))⟩,
  ⟨25024, .support (SupportBatch84.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok8 (by rfl) (by rfl))⟩,
  ⟨25026, .support (SupportBatch84.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok8 (by rfl) (by rfl))⟩,
  ⟨25031, .support (SupportBatch84.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok9 (by rfl) (by rfl))⟩,
  ⟨25033, .support (SupportBatch84.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok9 (by rfl) (by rfl))⟩,
  ⟨25055, .support (SupportBatch84.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok9 (by rfl) (by rfl))⟩,
  ⟨25062, .support (SupportBatch84.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok10 (by rfl) (by rfl))⟩,
  ⟨25064, .support (SupportBatch84.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok10 (by rfl) (by rfl))⟩,
  ⟨25074, .support (SupportBatch84.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok10 (by rfl) (by rfl))⟩,
  ⟨25113, .support (SupportBatch84.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok11 (by rfl) (by rfl))⟩,
  ⟨25132, .support (SupportBatch84.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok12 (by rfl) (by rfl))⟩,
  ⟨25136, .support (SupportBatch84.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok12 (by rfl) (by rfl))⟩,
  ⟨25137, .support (SupportBatch84.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch84.ok13 (by rfl) (by rfl))⟩,
  ⟨25139, .support (SupportBatch84.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch84.ok13 (by rfl) (by rfl))⟩,
  ⟨25143, .support (SupportBatch84.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch84.ok13 (by rfl) (by rfl))⟩,
  ⟨25146, .support (SupportBatch84.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch84.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block427.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block427.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes427
