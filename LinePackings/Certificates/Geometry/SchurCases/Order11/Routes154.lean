module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block154
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes154
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨22692, .support (SupportBatch46.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok5 (by rfl) (by rfl))⟩,
  ⟨22693, .support (SupportBatch46.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok6 (by rfl) (by rfl))⟩,
  ⟨22694, .support (SupportBatch46.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok6 (by rfl) (by rfl))⟩,
  ⟨22695, .support (SupportBatch46.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok6 (by rfl) (by rfl))⟩,
  ⟨22696, .support (SupportBatch46.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok6 (by rfl) (by rfl))⟩,
  ⟨22697, .support (SupportBatch46.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok7 (by rfl) (by rfl))⟩,
  ⟨22709, .support (SupportBatch46.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok7 (by rfl) (by rfl))⟩,
  ⟨22712, .support (SupportBatch46.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok7 (by rfl) (by rfl))⟩,
  ⟨22722, .support (SupportBatch46.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok7 (by rfl) (by rfl))⟩,
  ⟨22728, .support (SupportBatch46.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok8 (by rfl) (by rfl))⟩,
  ⟨22738, .support (SupportBatch46.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok8 (by rfl) (by rfl))⟩,
  ⟨22755, .support (SupportBatch46.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok8 (by rfl) (by rfl))⟩,
  ⟨22764, .support (SupportBatch46.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok8 (by rfl) (by rfl))⟩,
  ⟨22767, .support (SupportBatch46.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok9 (by rfl) (by rfl))⟩,
  ⟨22769, .support (SupportBatch46.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok9 (by rfl) (by rfl))⟩,
  ⟨22773, .support (SupportBatch46.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok9 (by rfl) (by rfl))⟩,
  ⟨22777, .support (SupportBatch46.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok10 (by rfl) (by rfl))⟩,
  ⟨22778, .support (SupportBatch46.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok10 (by rfl) (by rfl))⟩,
  ⟨22791, .support (SupportBatch46.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok11 (by rfl) (by rfl))⟩,
  ⟨22792, .support (SupportBatch46.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok11 (by rfl) (by rfl))⟩,
  ⟨22793, .support (SupportBatch46.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok11 (by rfl) (by rfl))⟩,
  ⟨22794, .support (SupportBatch46.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok11 (by rfl) (by rfl))⟩,
  ⟨22795, .support (SupportBatch46.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok12 (by rfl) (by rfl))⟩,
  ⟨22796, .support (SupportBatch46.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok12 (by rfl) (by rfl))⟩,
  ⟨22797, .support (SupportBatch46.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok12 (by rfl) (by rfl))⟩,
  ⟨22798, .support (SupportBatch46.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok12 (by rfl) (by rfl))⟩,
  ⟨22799, .support (SupportBatch46.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok13 (by rfl) (by rfl))⟩,
  ⟨22800, .support (SupportBatch46.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok13 (by rfl) (by rfl))⟩,
  ⟨22801, .support (SupportBatch46.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok13 (by rfl) (by rfl))⟩,
  ⟨22802, .support (SupportBatch46.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok13 (by rfl) (by rfl))⟩,
  ⟨22803, .support (SupportBatch46.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok14 (by rfl) (by rfl))⟩,
  ⟨22804, .support (SupportBatch46.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok14 (by rfl) (by rfl))⟩,
  ⟨22808, .support (SupportBatch46.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok14 (by rfl) (by rfl))⟩,
  ⟨22810, .support (SupportBatch46.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok14 (by rfl) (by rfl))⟩,
  ⟨22813, .support (SupportBatch46.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok15 (by rfl) (by rfl))⟩,
  ⟨22814, .support (SupportBatch46.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok15 (by rfl) (by rfl))⟩,
  ⟨22818, .support (SupportBatch46.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok15 (by rfl) (by rfl))⟩,
  ⟨22820, .support (SupportBatch46.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok15 (by rfl) (by rfl))⟩,
  ⟨22822, .support (SupportBatch46.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok16 (by rfl) (by rfl))⟩,
  ⟨22825, .support (SupportBatch46.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok16 (by rfl) (by rfl))⟩,
  ⟨22827, .support (SupportBatch46.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block154.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block154.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes154
