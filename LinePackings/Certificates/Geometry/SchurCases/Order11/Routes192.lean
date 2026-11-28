module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block192
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes192
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨32163, .support (SupportBatch54.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok5 (by rfl) (by rfl))⟩,
  ⟨32166, .support (SupportBatch54.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok5 (by rfl) (by rfl))⟩,
  ⟨32167, .support (SupportBatch54.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok6 (by rfl) (by rfl))⟩,
  ⟨32172, .support (SupportBatch54.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok6 (by rfl) (by rfl))⟩,
  ⟨32198, .support (SupportBatch54.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok6 (by rfl) (by rfl))⟩,
  ⟨32199, .support (SupportBatch54.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok7 (by rfl) (by rfl))⟩,
  ⟨32200, .support (SupportBatch54.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok7 (by rfl) (by rfl))⟩,
  ⟨32203, .support (SupportBatch54.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok7 (by rfl) (by rfl))⟩,
  ⟨32204, .support (SupportBatch54.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok7 (by rfl) (by rfl))⟩,
  ⟨32208, .support (SupportBatch54.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok8 (by rfl) (by rfl))⟩,
  ⟨32216, .support (SupportBatch54.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok8 (by rfl) (by rfl))⟩,
  ⟨32220, .support (SupportBatch54.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok8 (by rfl) (by rfl))⟩,
  ⟨32223, .support (SupportBatch54.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok8 (by rfl) (by rfl))⟩,
  ⟨32226, .support (SupportBatch54.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok9 (by rfl) (by rfl))⟩,
  ⟨32229, .support (SupportBatch54.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok9 (by rfl) (by rfl))⟩,
  ⟨32231, .support (SupportBatch54.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok9 (by rfl) (by rfl))⟩,
  ⟨32236, .support (SupportBatch54.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok10 (by rfl) (by rfl))⟩,
  ⟨32242, .support (SupportBatch54.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok10 (by rfl) (by rfl))⟩,
  ⟨32243, .support (SupportBatch54.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok10 (by rfl) (by rfl))⟩,
  ⟨32246, .support (SupportBatch54.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok10 (by rfl) (by rfl))⟩,
  ⟨32247, .support (SupportBatch54.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok11 (by rfl) (by rfl))⟩,
  ⟨32249, .support (SupportBatch54.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok11 (by rfl) (by rfl))⟩,
  ⟨32250, .support (SupportBatch54.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok11 (by rfl) (by rfl))⟩,
  ⟨32259, .support (SupportBatch54.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok11 (by rfl) (by rfl))⟩,
  ⟨32268, .support (SupportBatch54.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok12 (by rfl) (by rfl))⟩,
  ⟨32270, .support (SupportBatch54.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok12 (by rfl) (by rfl))⟩,
  ⟨32276, .support (SupportBatch54.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok12 (by rfl) (by rfl))⟩,
  ⟨32285, .support (SupportBatch54.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok12 (by rfl) (by rfl))⟩,
  ⟨32286, .support (SupportBatch54.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok13 (by rfl) (by rfl))⟩,
  ⟨32288, .support (SupportBatch54.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok13 (by rfl) (by rfl))⟩,
  ⟨32290, .support (SupportBatch54.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok13 (by rfl) (by rfl))⟩,
  ⟨32296, .support (SupportBatch54.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok13 (by rfl) (by rfl))⟩,
  ⟨32297, .support (SupportBatch54.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok14 (by rfl) (by rfl))⟩,
  ⟨32298, .support (SupportBatch54.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok14 (by rfl) (by rfl))⟩,
  ⟨32302, .support (SupportBatch54.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok14 (by rfl) (by rfl))⟩,
  ⟨32303, .support (SupportBatch54.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok14 (by rfl) (by rfl))⟩,
  ⟨32306, .support (SupportBatch54.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok15 (by rfl) (by rfl))⟩,
  ⟨32310, .support (SupportBatch54.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok15 (by rfl) (by rfl))⟩,
  ⟨32312, .support (SupportBatch54.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok15 (by rfl) (by rfl))⟩,
  ⟨32313, .support (SupportBatch54.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok15 (by rfl) (by rfl))⟩,
  ⟨32316, .support (SupportBatch54.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok16 (by rfl) (by rfl))⟩,
  ⟨32321, .support (SupportBatch54.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok16 (by rfl) (by rfl))⟩,
  ⟨32331, .support (SupportBatch54.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok16 (by rfl) (by rfl))⟩,
  ⟨32339, .support (SupportBatch54.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok17 (by rfl) (by rfl))⟩,
  ⟨32363, .support (SupportBatch54.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok17 (by rfl) (by rfl))⟩,
  ⟨32370, .support (SupportBatch54.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok17 (by rfl) (by rfl))⟩,
  ⟨32397, .support (SupportBatch54.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block192.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block192.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes192
