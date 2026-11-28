module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block277
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch58

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes277
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15978, .support (SupportBatch58.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok7 (by rfl) (by rfl))⟩,
  ⟨15980, .support (SupportBatch58.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok7 (by rfl) (by rfl))⟩,
  ⟨15998, .support (SupportBatch58.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok8 (by rfl) (by rfl))⟩,
  ⟨16001, .support (SupportBatch58.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok8 (by rfl) (by rfl))⟩,
  ⟨16005, .support (SupportBatch58.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok9 (by rfl) (by rfl))⟩,
  ⟨16007, .support (SupportBatch58.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok9 (by rfl) (by rfl))⟩,
  ⟨16011, .support (SupportBatch58.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok10 (by rfl) (by rfl))⟩,
  ⟨16013, .support (SupportBatch58.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok10 (by rfl) (by rfl))⟩,
  ⟨16018, .support (SupportBatch58.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok10 (by rfl) (by rfl))⟩,
  ⟨16020, .support (SupportBatch58.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok10 (by rfl) (by rfl))⟩,
  ⟨16021, .support (SupportBatch58.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok11 (by rfl) (by rfl))⟩,
  ⟨16023, .support (SupportBatch58.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok11 (by rfl) (by rfl))⟩,
  ⟨16024, .support (SupportBatch58.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok11 (by rfl) (by rfl))⟩,
  ⟨16025, .support (SupportBatch58.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok11 (by rfl) (by rfl))⟩,
  ⟨16028, .support (SupportBatch58.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok12 (by rfl) (by rfl))⟩,
  ⟨16030, .support (SupportBatch58.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok12 (by rfl) (by rfl))⟩,
  ⟨16032, .support (SupportBatch58.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok12 (by rfl) (by rfl))⟩,
  ⟨16039, .support (SupportBatch58.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok13 (by rfl) (by rfl))⟩,
  ⟨16047, .support (SupportBatch58.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok13 (by rfl) (by rfl))⟩,
  ⟨16048, .support (SupportBatch58.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok13 (by rfl) (by rfl))⟩,
  ⟨16050, .support (SupportBatch58.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok14 (by rfl) (by rfl))⟩,
  ⟨16052, .support (SupportBatch58.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok14 (by rfl) (by rfl))⟩,
  ⟨16054, .support (SupportBatch58.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok14 (by rfl) (by rfl))⟩,
  ⟨16055, .support (SupportBatch58.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok14 (by rfl) (by rfl))⟩,
  ⟨16075, .support (SupportBatch58.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok15 (by rfl) (by rfl))⟩,
  ⟨16082, .support (SupportBatch58.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block277.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block277.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes277
