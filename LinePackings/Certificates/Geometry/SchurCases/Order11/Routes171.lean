module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block171
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes171
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24652, .support (SupportBatch49.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok27 (by rfl) (by rfl))⟩,
  ⟨24656, .support (SupportBatch49.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok27 (by rfl) (by rfl))⟩,
  ⟨24669, .support (SupportBatch49.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok28 (by rfl) (by rfl))⟩,
  ⟨24672, .support (SupportBatch49.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok28 (by rfl) (by rfl))⟩,
  ⟨24673, .support (SupportBatch49.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok28 (by rfl) (by rfl))⟩,
  ⟨24674, .support (SupportBatch49.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok28 (by rfl) (by rfl))⟩,
  ⟨24675, .support (SupportBatch49.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok29 (by rfl) (by rfl))⟩,
  ⟨24676, .support (SupportBatch49.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok29 (by rfl) (by rfl))⟩,
  ⟨24681, .support (SupportBatch49.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok29 (by rfl) (by rfl))⟩,
  ⟨24682, .support (SupportBatch49.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok29 (by rfl) (by rfl))⟩,
  ⟨24685, .support (SupportBatch49.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok30 (by rfl) (by rfl))⟩,
  ⟨24687, .support (SupportBatch49.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok30 (by rfl) (by rfl))⟩,
  ⟨24688, .support (SupportBatch49.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok30 (by rfl) (by rfl))⟩,
  ⟨24702, .support (SupportBatch49.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok31 (by rfl) (by rfl))⟩,
  ⟨24722, .support (SupportBatch49.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok31 (by rfl) (by rfl))⟩,
  ⟨24742, .support (SupportBatch49.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok31 (by rfl) (by rfl))⟩,
  ⟨24744, .support (SupportBatch49.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok31 (by rfl) (by rfl))⟩,
  ⟨24747, .support (SupportBatch49.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok32 (by rfl) (by rfl))⟩,
  ⟨24757, .support (SupportBatch49.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok32 (by rfl) (by rfl))⟩,
  ⟨24758, .support (SupportBatch49.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok32 (by rfl) (by rfl))⟩,
  ⟨24759, .support (SupportBatch49.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok32 (by rfl) (by rfl))⟩,
  ⟨24761, .support (SupportBatch49.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok33 (by rfl) (by rfl))⟩,
  ⟨24762, .support (SupportBatch49.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok33 (by rfl) (by rfl))⟩,
  ⟨24767, .support (SupportBatch49.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok33 (by rfl) (by rfl))⟩,
  ⟨24769, .support (SupportBatch49.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok33 (by rfl) (by rfl))⟩,
  ⟨24773, .support (SupportBatch49.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok34 (by rfl) (by rfl))⟩,
  ⟨24775, .support (SupportBatch49.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok34 (by rfl) (by rfl))⟩,
  ⟨24777, .support (SupportBatch49.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok34 (by rfl) (by rfl))⟩,
  ⟨24778, .support (SupportBatch49.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok34 (by rfl) (by rfl))⟩,
  ⟨24779, .support (SupportBatch49.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok35 (by rfl) (by rfl))⟩,
  ⟨24781, .support (SupportBatch49.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok35 (by rfl) (by rfl))⟩,
  ⟨24782, .support (SupportBatch49.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok35 (by rfl) (by rfl))⟩,
  ⟨24786, .support (SupportBatch49.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block171.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block171.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes171
