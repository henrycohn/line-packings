module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block42
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch11

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes42
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3156, .support (SupportBatch11.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok8 (by rfl) (by rfl))⟩,
  ⟨3158, .support (SupportBatch11.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok9 (by rfl) (by rfl))⟩,
  ⟨3159, .support (SupportBatch11.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok9 (by rfl) (by rfl))⟩,
  ⟨3175, .support (SupportBatch11.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok9 (by rfl) (by rfl))⟩,
  ⟨3176, .support (SupportBatch11.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok9 (by rfl) (by rfl))⟩,
  ⟨3177, .support (SupportBatch11.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok10 (by rfl) (by rfl))⟩,
  ⟨3178, .support (SupportBatch11.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok10 (by rfl) (by rfl))⟩,
  ⟨3179, .support (SupportBatch11.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok10 (by rfl) (by rfl))⟩,
  ⟨3181, .support (SupportBatch11.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok10 (by rfl) (by rfl))⟩,
  ⟨3182, .support (SupportBatch11.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok11 (by rfl) (by rfl))⟩,
  ⟨3183, .support (SupportBatch11.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok11 (by rfl) (by rfl))⟩,
  ⟨3184, .support (SupportBatch11.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok11 (by rfl) (by rfl))⟩,
  ⟨3185, .support (SupportBatch11.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok11 (by rfl) (by rfl))⟩,
  ⟨3186, .support (SupportBatch11.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok12 (by rfl) (by rfl))⟩,
  ⟨3188, .support (SupportBatch11.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok12 (by rfl) (by rfl))⟩,
  ⟨3192, .support (SupportBatch11.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok12 (by rfl) (by rfl))⟩,
  ⟨3194, .support (SupportBatch11.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok12 (by rfl) (by rfl))⟩,
  ⟨3195, .support (SupportBatch11.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok13 (by rfl) (by rfl))⟩,
  ⟨3197, .support (SupportBatch11.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok13 (by rfl) (by rfl))⟩,
  ⟨3198, .support (SupportBatch11.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok13 (by rfl) (by rfl))⟩,
  ⟨3199, .support (SupportBatch11.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok13 (by rfl) (by rfl))⟩,
  ⟨3200, .support (SupportBatch11.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok14 (by rfl) (by rfl))⟩,
  ⟨3204, .support (SupportBatch11.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok14 (by rfl) (by rfl))⟩,
  ⟨3206, .support (SupportBatch11.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok14 (by rfl) (by rfl))⟩,
  ⟨3207, .support (SupportBatch11.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok14 (by rfl) (by rfl))⟩,
  ⟨3209, .support (SupportBatch11.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok15 (by rfl) (by rfl))⟩,
  ⟨3210, .support (SupportBatch11.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok15 (by rfl) (by rfl))⟩,
  ⟨3211, .support (SupportBatch11.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok15 (by rfl) (by rfl))⟩,
  ⟨3213, .support (SupportBatch11.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok16 (by rfl) (by rfl))⟩,
  ⟨3214, .support (SupportBatch11.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok16 (by rfl) (by rfl))⟩,
  ⟨3215, .support (SupportBatch11.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok16 (by rfl) (by rfl))⟩,
  ⟨3216, .support (SupportBatch11.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok16 (by rfl) (by rfl))⟩,
  ⟨3217, .support (SupportBatch11.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok17 (by rfl) (by rfl))⟩,
  ⟨3218, .support (SupportBatch11.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok17 (by rfl) (by rfl))⟩,
  ⟨3221, .support (SupportBatch11.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok17 (by rfl) (by rfl))⟩,
  ⟨3222, .support (SupportBatch11.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok17 (by rfl) (by rfl))⟩,
  ⟨3223, .support (SupportBatch11.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok18 (by rfl) (by rfl))⟩,
  ⟨3225, .support (SupportBatch11.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok18 (by rfl) (by rfl))⟩,
  ⟨3226, .support (SupportBatch11.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok18 (by rfl) (by rfl))⟩,
  ⟨3227, .support (SupportBatch11.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok18 (by rfl) (by rfl))⟩,
  ⟨3233, .support (SupportBatch11.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok19 (by rfl) (by rfl))⟩,
  ⟨3234, .support (SupportBatch11.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok19 (by rfl) (by rfl))⟩,
  ⟨3235, .support (SupportBatch11.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok19 (by rfl) (by rfl))⟩,
  ⟨3237, .support (SupportBatch11.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok20 (by rfl) (by rfl))⟩,
  ⟨3238, .support (SupportBatch11.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok20 (by rfl) (by rfl))⟩,
  ⟨3239, .support (SupportBatch11.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok20 (by rfl) (by rfl))⟩,
  ⟨3240, .support (SupportBatch11.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok20 (by rfl) (by rfl))⟩,
  ⟨3241, .support (SupportBatch11.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok21 (by rfl) (by rfl))⟩,
  ⟨3242, .support (SupportBatch11.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok21 (by rfl) (by rfl))⟩,
  ⟨3243, .support (SupportBatch11.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok21 (by rfl) (by rfl))⟩,
  ⟨3244, .support (SupportBatch11.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok21 (by rfl) (by rfl))⟩,
  ⟨3245, .support (SupportBatch11.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block42.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block42.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes42
