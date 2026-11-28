module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block184
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes184
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11008, .support (SupportBatch40.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok4 (by rfl) (by rfl))⟩,
  ⟨11009, .support (SupportBatch40.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok5 (by rfl) (by rfl))⟩,
  ⟨11010, .support (SupportBatch40.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok5 (by rfl) (by rfl))⟩,
  ⟨11012, .support (SupportBatch40.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok5 (by rfl) (by rfl))⟩,
  ⟨11013, .support (SupportBatch40.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok5 (by rfl) (by rfl))⟩,
  ⟨11014, .support (SupportBatch40.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok6 (by rfl) (by rfl))⟩,
  ⟨11015, .support (SupportBatch40.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok6 (by rfl) (by rfl))⟩,
  ⟨11017, .support (SupportBatch40.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok6 (by rfl) (by rfl))⟩,
  ⟨11018, .support (SupportBatch40.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok6 (by rfl) (by rfl))⟩,
  ⟨11019, .support (SupportBatch40.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok7 (by rfl) (by rfl))⟩,
  ⟨11022, .support (SupportBatch40.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok7 (by rfl) (by rfl))⟩,
  ⟨11023, .support (SupportBatch40.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok7 (by rfl) (by rfl))⟩,
  ⟨11024, .support (SupportBatch40.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok7 (by rfl) (by rfl))⟩,
  ⟨11025, .support (SupportBatch40.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok8 (by rfl) (by rfl))⟩,
  ⟨11026, .support (SupportBatch40.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok8 (by rfl) (by rfl))⟩,
  ⟨11027, .support (SupportBatch40.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok8 (by rfl) (by rfl))⟩,
  ⟨11028, .support (SupportBatch40.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok8 (by rfl) (by rfl))⟩,
  ⟨11029, .support (SupportBatch40.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok9 (by rfl) (by rfl))⟩,
  ⟨11031, .support (SupportBatch40.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok9 (by rfl) (by rfl))⟩,
  ⟨11032, .support (SupportBatch40.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok9 (by rfl) (by rfl))⟩,
  ⟨11033, .support (SupportBatch40.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok9 (by rfl) (by rfl))⟩,
  ⟨11034, .support (SupportBatch40.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok10 (by rfl) (by rfl))⟩,
  ⟨11035, .support (SupportBatch40.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok10 (by rfl) (by rfl))⟩,
  ⟨11036, .support (SupportBatch40.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok10 (by rfl) (by rfl))⟩,
  ⟨11037, .support (SupportBatch40.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok10 (by rfl) (by rfl))⟩,
  ⟨11039, .support (SupportBatch40.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok11 (by rfl) (by rfl))⟩,
  ⟨11040, .support (SupportBatch40.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok11 (by rfl) (by rfl))⟩,
  ⟨11041, .support (SupportBatch40.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok11 (by rfl) (by rfl))⟩,
  ⟨11042, .support (SupportBatch40.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block184.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block184.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes184
