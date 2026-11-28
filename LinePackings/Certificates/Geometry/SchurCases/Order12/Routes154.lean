module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block154
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes154
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9668, .support (SupportBatch34.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok37 (by rfl) (by rfl))⟩,
  ⟨9670, .support (SupportBatch34.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok37 (by rfl) (by rfl))⟩,
  ⟨9671, .support (SupportBatch34.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok37 (by rfl) (by rfl))⟩,
  ⟨9672, .support (SupportBatch34.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok37 (by rfl) (by rfl))⟩,
  ⟨9674, .support (SupportBatch34.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok38 (by rfl) (by rfl))⟩,
  ⟨9675, .support (SupportBatch34.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok38 (by rfl) (by rfl))⟩,
  ⟨9676, .support (SupportBatch34.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok38 (by rfl) (by rfl))⟩,
  ⟨9677, .support (SupportBatch34.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok38 (by rfl) (by rfl))⟩,
  ⟨9678, .support (SupportBatch34.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok39 (by rfl) (by rfl))⟩,
  ⟨9679, .support (SupportBatch34.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok39 (by rfl) (by rfl))⟩,
  ⟨9680, .support (SupportBatch34.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok39 (by rfl) (by rfl))⟩,
  ⟨9681, .support (SupportBatch34.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok39 (by rfl) (by rfl))⟩,
  ⟨9682, .support (SupportBatch34.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok40 (by rfl) (by rfl))⟩,
  ⟨9683, .support (SupportBatch34.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok40 (by rfl) (by rfl))⟩,
  ⟨9687, .support (SupportBatch34.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok41 (by rfl) (by rfl))⟩,
  ⟨9688, .support (SupportBatch34.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok41 (by rfl) (by rfl))⟩,
  ⟨9690, .support (SupportBatch34.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok41 (by rfl) (by rfl))⟩,
  ⟨9691, .support (SupportBatch34.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok42 (by rfl) (by rfl))⟩,
  ⟨9692, .support (SupportBatch34.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok42 (by rfl) (by rfl))⟩,
  ⟨9693, .support (SupportBatch34.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok42 (by rfl) (by rfl))⟩,
  ⟨9695, .support (SupportBatch34.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok42 (by rfl) (by rfl))⟩,
  ⟨9696, .support (SupportBatch34.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok43 (by rfl) (by rfl))⟩,
  ⟨9698, .support (SupportBatch34.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok43 (by rfl) (by rfl))⟩,
  ⟨9699, .support (SupportBatch34.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok43 (by rfl) (by rfl))⟩,
  ⟨9700, .support (SupportBatch34.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok43 (by rfl) (by rfl))⟩,
  ⟨9701, .support (SupportBatch34.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok44 (by rfl) (by rfl))⟩,
  ⟨9703, .support (SupportBatch34.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok44 (by rfl) (by rfl))⟩,
  ⟨9705, .support (SupportBatch34.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok44 (by rfl) (by rfl))⟩,
  ⟨9706, .support (SupportBatch34.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block154.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block154.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes154
