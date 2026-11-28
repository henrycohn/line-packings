module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block174
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes174
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10497, .support (SupportBatch38.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok8 (by rfl) (by rfl))⟩,
  ⟨10498, .support (SupportBatch38.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok8 (by rfl) (by rfl))⟩,
  ⟨10499, .support (SupportBatch38.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok8 (by rfl) (by rfl))⟩,
  ⟨10500, .support (SupportBatch38.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok9 (by rfl) (by rfl))⟩,
  ⟨10501, .support (SupportBatch38.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok9 (by rfl) (by rfl))⟩,
  ⟨10502, .support (SupportBatch38.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok9 (by rfl) (by rfl))⟩,
  ⟨10503, .support (SupportBatch38.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok9 (by rfl) (by rfl))⟩,
  ⟨10504, .support (SupportBatch38.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok10 (by rfl) (by rfl))⟩,
  ⟨10505, .support (SupportBatch38.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok10 (by rfl) (by rfl))⟩,
  ⟨10506, .support (SupportBatch38.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok10 (by rfl) (by rfl))⟩,
  ⟨10507, .support (SupportBatch38.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok10 (by rfl) (by rfl))⟩,
  ⟨10508, .support (SupportBatch38.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok11 (by rfl) (by rfl))⟩,
  ⟨10509, .support (SupportBatch38.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok11 (by rfl) (by rfl))⟩,
  ⟨10510, .support (SupportBatch38.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok11 (by rfl) (by rfl))⟩,
  ⟨10511, .support (SupportBatch38.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok11 (by rfl) (by rfl))⟩,
  ⟨10512, .support (SupportBatch38.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok12 (by rfl) (by rfl))⟩,
  ⟨10513, .support (SupportBatch38.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok12 (by rfl) (by rfl))⟩,
  ⟨10514, .support (SupportBatch38.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok12 (by rfl) (by rfl))⟩,
  ⟨10515, .support (SupportBatch38.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok12 (by rfl) (by rfl))⟩,
  ⟨10516, .support (SupportBatch38.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok13 (by rfl) (by rfl))⟩,
  ⟨10517, .support (SupportBatch38.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok13 (by rfl) (by rfl))⟩,
  ⟨10518, .support (SupportBatch38.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok13 (by rfl) (by rfl))⟩,
  ⟨10519, .support (SupportBatch38.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok13 (by rfl) (by rfl))⟩,
  ⟨10520, .support (SupportBatch38.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok14 (by rfl) (by rfl))⟩,
  ⟨10521, .support (SupportBatch38.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok14 (by rfl) (by rfl))⟩,
  ⟨10523, .support (SupportBatch38.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok14 (by rfl) (by rfl))⟩,
  ⟨10524, .support (SupportBatch38.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok14 (by rfl) (by rfl))⟩,
  ⟨10525, .support (SupportBatch38.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok15 (by rfl) (by rfl))⟩,
  ⟨10528, .support (SupportBatch38.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok15 (by rfl) (by rfl))⟩,
  ⟨10529, .support (SupportBatch38.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok16 (by rfl) (by rfl))⟩,
  ⟨10531, .support (SupportBatch38.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok16 (by rfl) (by rfl))⟩,
  ⟨10532, .support (SupportBatch38.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok16 (by rfl) (by rfl))⟩,
  ⟨10533, .support (SupportBatch38.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok17 (by rfl) (by rfl))⟩,
  ⟨10534, .support (SupportBatch38.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok17 (by rfl) (by rfl))⟩,
  ⟨10535, .support (SupportBatch38.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok17 (by rfl) (by rfl))⟩,
  ⟨10536, .support (SupportBatch38.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok17 (by rfl) (by rfl))⟩,
  ⟨10538, .support (SupportBatch38.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok18 (by rfl) (by rfl))⟩,
  ⟨10539, .support (SupportBatch38.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block174.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block174.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes174
