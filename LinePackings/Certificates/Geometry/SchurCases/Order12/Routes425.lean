module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block425
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch83

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes425
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨24228, .support (SupportBatch83.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok18 (by rfl) (by rfl))⟩,
  ⟨24242, .support (SupportBatch83.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok19 (by rfl) (by rfl))⟩,
  ⟨24295, .support (SupportBatch83.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok19 (by rfl) (by rfl))⟩,
  ⟨24346, .support (SupportBatch83.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok20 (by rfl) (by rfl))⟩,
  ⟨24347, .support (SupportBatch83.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok20 (by rfl) (by rfl))⟩,
  ⟨24361, .support (SupportBatch83.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok20 (by rfl) (by rfl))⟩,
  ⟨24367, .support (SupportBatch83.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok20 (by rfl) (by rfl))⟩,
  ⟨24382, .support (SupportBatch83.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok21 (by rfl) (by rfl))⟩,
  ⟨24392, .support (SupportBatch83.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok22 (by rfl) (by rfl))⟩,
  ⟨24399, .support (SupportBatch83.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok22 (by rfl) (by rfl))⟩,
  ⟨24402, .support (SupportBatch83.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok22 (by rfl) (by rfl))⟩,
  ⟨24471, .support (SupportBatch83.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok23 (by rfl) (by rfl))⟩,
  ⟨24475, .support (SupportBatch83.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok23 (by rfl) (by rfl))⟩,
  ⟨24480, .support (SupportBatch83.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok23 (by rfl) (by rfl))⟩,
  ⟨24481, .support (SupportBatch83.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok23 (by rfl) (by rfl))⟩,
  ⟨24486, .support (SupportBatch83.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok24 (by rfl) (by rfl))⟩,
  ⟨24492, .support (SupportBatch83.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok25 (by rfl) (by rfl))⟩,
  ⟨24493, .support (SupportBatch83.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok25 (by rfl) (by rfl))⟩,
  ⟨24494, .support (SupportBatch83.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok25 (by rfl) (by rfl))⟩,
  ⟨24497, .support (SupportBatch83.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok25 (by rfl) (by rfl))⟩,
  ⟨24505, .support (SupportBatch83.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok27 (by rfl) (by rfl))⟩,
  ⟨24506, .support (SupportBatch83.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok27 (by rfl) (by rfl))⟩,
  ⟨24516, .support (SupportBatch83.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok27 (by rfl) (by rfl))⟩,
  ⟨24525, .support (SupportBatch83.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok28 (by rfl) (by rfl))⟩,
  ⟨24527, .support (SupportBatch83.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok28 (by rfl) (by rfl))⟩,
  ⟨24564, .support (SupportBatch83.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch83.ok29 (by rfl) (by rfl))⟩,
  ⟨24566, .support (SupportBatch83.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch83.ok30 (by rfl) (by rfl))⟩,
  ⟨24569, .support (SupportBatch83.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch83.ok30 (by rfl) (by rfl))⟩,
  ⟨24574, .support (SupportBatch83.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch83.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block425.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block425.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes425
