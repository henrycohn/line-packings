module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block150
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes150
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9506, .support (SupportBatch34.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok6 (by rfl) (by rfl))⟩,
  ⟨9507, .support (SupportBatch34.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok7 (by rfl) (by rfl))⟩,
  ⟨9508, .support (SupportBatch34.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok7 (by rfl) (by rfl))⟩,
  ⟨9510, .support (SupportBatch34.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok7 (by rfl) (by rfl))⟩,
  ⟨9511, .support (SupportBatch34.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok7 (by rfl) (by rfl))⟩,
  ⟨9512, .support (SupportBatch34.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok8 (by rfl) (by rfl))⟩,
  ⟨9513, .support (SupportBatch34.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok8 (by rfl) (by rfl))⟩,
  ⟨9514, .support (SupportBatch34.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok8 (by rfl) (by rfl))⟩,
  ⟨9518, .support (SupportBatch34.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok9 (by rfl) (by rfl))⟩,
  ⟨9519, .support (SupportBatch34.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok9 (by rfl) (by rfl))⟩,
  ⟨9521, .support (SupportBatch34.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok10 (by rfl) (by rfl))⟩,
  ⟨9523, .support (SupportBatch34.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok10 (by rfl) (by rfl))⟩,
  ⟨9527, .support (SupportBatch34.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok10 (by rfl) (by rfl))⟩,
  ⟨9528, .support (SupportBatch34.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok10 (by rfl) (by rfl))⟩,
  ⟨9530, .support (SupportBatch34.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok11 (by rfl) (by rfl))⟩,
  ⟨9531, .support (SupportBatch34.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok11 (by rfl) (by rfl))⟩,
  ⟨9532, .support (SupportBatch34.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok11 (by rfl) (by rfl))⟩,
  ⟨9534, .support (SupportBatch34.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok11 (by rfl) (by rfl))⟩,
  ⟨9535, .support (SupportBatch34.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok12 (by rfl) (by rfl))⟩,
  ⟨9541, .support (SupportBatch34.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok12 (by rfl) (by rfl))⟩,
  ⟨9542, .support (SupportBatch34.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok12 (by rfl) (by rfl))⟩,
  ⟨9543, .support (SupportBatch34.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok12 (by rfl) (by rfl))⟩,
  ⟨9544, .support (SupportBatch34.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok13 (by rfl) (by rfl))⟩,
  ⟨9546, .support (SupportBatch34.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok13 (by rfl) (by rfl))⟩,
  ⟨9547, .support (SupportBatch34.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block150.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block150.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes150
