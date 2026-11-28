module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block47
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch12

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes47
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3634, .support (SupportBatch12.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok28 (by rfl) (by rfl))⟩,
  ⟨3635, .support (SupportBatch12.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok28 (by rfl) (by rfl))⟩,
  ⟨3636, .support (SupportBatch12.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok29 (by rfl) (by rfl))⟩,
  ⟨3637, .support (SupportBatch12.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok29 (by rfl) (by rfl))⟩,
  ⟨3638, .support (SupportBatch12.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok29 (by rfl) (by rfl))⟩,
  ⟨3639, .support (SupportBatch12.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok29 (by rfl) (by rfl))⟩,
  ⟨3640, .support (SupportBatch12.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok30 (by rfl) (by rfl))⟩,
  ⟨3641, .support (SupportBatch12.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok30 (by rfl) (by rfl))⟩,
  ⟨3642, .support (SupportBatch12.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok30 (by rfl) (by rfl))⟩,
  ⟨3643, .support (SupportBatch12.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok30 (by rfl) (by rfl))⟩,
  ⟨3644, .support (SupportBatch12.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok31 (by rfl) (by rfl))⟩,
  ⟨3645, .support (SupportBatch12.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok31 (by rfl) (by rfl))⟩,
  ⟨3646, .support (SupportBatch12.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok31 (by rfl) (by rfl))⟩,
  ⟨3647, .support (SupportBatch12.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok31 (by rfl) (by rfl))⟩,
  ⟨3650, .support (SupportBatch12.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok32 (by rfl) (by rfl))⟩,
  ⟨3651, .support (SupportBatch12.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok32 (by rfl) (by rfl))⟩,
  ⟨3652, .support (SupportBatch12.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok32 (by rfl) (by rfl))⟩,
  ⟨3653, .support (SupportBatch12.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok32 (by rfl) (by rfl))⟩,
  ⟨3654, .support (SupportBatch12.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok33 (by rfl) (by rfl))⟩,
  ⟨3655, .support (SupportBatch12.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok33 (by rfl) (by rfl))⟩,
  ⟨3656, .support (SupportBatch12.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok33 (by rfl) (by rfl))⟩,
  ⟨3657, .support (SupportBatch12.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok33 (by rfl) (by rfl))⟩,
  ⟨3661, .support (SupportBatch12.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok34 (by rfl) (by rfl))⟩,
  ⟨3662, .support (SupportBatch12.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok34 (by rfl) (by rfl))⟩,
  ⟨3664, .support (SupportBatch12.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok35 (by rfl) (by rfl))⟩,
  ⟨3677, .support (SupportBatch12.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok36 (by rfl) (by rfl))⟩,
  ⟨3678, .support (SupportBatch12.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok36 (by rfl) (by rfl))⟩,
  ⟨3679, .support (SupportBatch12.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok36 (by rfl) (by rfl))⟩,
  ⟨3680, .support (SupportBatch12.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok36 (by rfl) (by rfl))⟩,
  ⟨3681, .support (SupportBatch12.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok37 (by rfl) (by rfl))⟩,
  ⟨3683, .support (SupportBatch12.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok37 (by rfl) (by rfl))⟩,
  ⟨3685, .support (SupportBatch12.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok37 (by rfl) (by rfl))⟩,
  ⟨3688, .support (SupportBatch12.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok37 (by rfl) (by rfl))⟩,
  ⟨3689, .support (SupportBatch12.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok38 (by rfl) (by rfl))⟩,
  ⟨3691, .support (SupportBatch12.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok38 (by rfl) (by rfl))⟩,
  ⟨3692, .support (SupportBatch12.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block47.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block47.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes47
