module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block51
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch13

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes51
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3795, .support (SupportBatch13.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok7 (by rfl) (by rfl))⟩,
  ⟨3796, .support (SupportBatch13.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok8 (by rfl) (by rfl))⟩,
  ⟨3797, .support (SupportBatch13.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok8 (by rfl) (by rfl))⟩,
  ⟨3803, .support (SupportBatch13.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok8 (by rfl) (by rfl))⟩,
  ⟨3804, .support (SupportBatch13.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok8 (by rfl) (by rfl))⟩,
  ⟨3805, .support (SupportBatch13.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok9 (by rfl) (by rfl))⟩,
  ⟨3806, .support (SupportBatch13.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok9 (by rfl) (by rfl))⟩,
  ⟨3807, .support (SupportBatch13.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok9 (by rfl) (by rfl))⟩,
  ⟨3809, .support (SupportBatch13.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok9 (by rfl) (by rfl))⟩,
  ⟨3811, .support (SupportBatch13.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok10 (by rfl) (by rfl))⟩,
  ⟨3822, .support (SupportBatch13.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok10 (by rfl) (by rfl))⟩,
  ⟨3823, .support (SupportBatch13.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok10 (by rfl) (by rfl))⟩,
  ⟨3824, .support (SupportBatch13.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok10 (by rfl) (by rfl))⟩,
  ⟨3825, .support (SupportBatch13.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok11 (by rfl) (by rfl))⟩,
  ⟨3829, .support (SupportBatch13.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok11 (by rfl) (by rfl))⟩,
  ⟨3830, .support (SupportBatch13.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok11 (by rfl) (by rfl))⟩,
  ⟨3833, .support (SupportBatch13.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok11 (by rfl) (by rfl))⟩,
  ⟨3834, .support (SupportBatch13.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok12 (by rfl) (by rfl))⟩,
  ⟨3836, .support (SupportBatch13.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok12 (by rfl) (by rfl))⟩,
  ⟨3838, .support (SupportBatch13.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok12 (by rfl) (by rfl))⟩,
  ⟨3839, .support (SupportBatch13.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok12 (by rfl) (by rfl))⟩,
  ⟨3844, .support (SupportBatch13.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok13 (by rfl) (by rfl))⟩,
  ⟨3846, .support (SupportBatch13.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok13 (by rfl) (by rfl))⟩,
  ⟨3847, .support (SupportBatch13.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok13 (by rfl) (by rfl))⟩,
  ⟨3849, .support (SupportBatch13.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok13 (by rfl) (by rfl))⟩,
  ⟨3850, .support (SupportBatch13.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok14 (by rfl) (by rfl))⟩,
  ⟨3853, .support (SupportBatch13.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok14 (by rfl) (by rfl))⟩,
  ⟨3855, .support (SupportBatch13.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok14 (by rfl) (by rfl))⟩,
  ⟨3856, .support (SupportBatch13.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok14 (by rfl) (by rfl))⟩,
  ⟨3857, .support (SupportBatch13.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok15 (by rfl) (by rfl))⟩,
  ⟨3862, .support (SupportBatch13.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok15 (by rfl) (by rfl))⟩,
  ⟨3864, .support (SupportBatch13.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block51.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block51.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes51
