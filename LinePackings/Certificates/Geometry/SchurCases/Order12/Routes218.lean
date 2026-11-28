module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block218
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes218
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12617, .support (SupportBatch46.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok39 (by rfl) (by rfl))⟩,
  ⟨12619, .support (SupportBatch46.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok40 (by rfl) (by rfl))⟩,
  ⟨12620, .support (SupportBatch46.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok40 (by rfl) (by rfl))⟩,
  ⟨12621, .support (SupportBatch46.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok40 (by rfl) (by rfl))⟩,
  ⟨12623, .support (SupportBatch46.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok40 (by rfl) (by rfl))⟩,
  ⟨12625, .support (SupportBatch46.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok41 (by rfl) (by rfl))⟩,
  ⟨12626, .support (SupportBatch46.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok41 (by rfl) (by rfl))⟩,
  ⟨12627, .support (SupportBatch46.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok41 (by rfl) (by rfl))⟩,
  ⟨12628, .support (SupportBatch46.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok41 (by rfl) (by rfl))⟩,
  ⟨12630, .support (SupportBatch46.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok42 (by rfl) (by rfl))⟩,
  ⟨12631, .support (SupportBatch46.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok42 (by rfl) (by rfl))⟩,
  ⟨12632, .support (SupportBatch46.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok42 (by rfl) (by rfl))⟩,
  ⟨12633, .support (SupportBatch46.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok42 (by rfl) (by rfl))⟩,
  ⟨12634, .support (SupportBatch46.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok43 (by rfl) (by rfl))⟩,
  ⟨12635, .support (SupportBatch46.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok43 (by rfl) (by rfl))⟩,
  ⟨12636, .support (SupportBatch46.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok43 (by rfl) (by rfl))⟩,
  ⟨12637, .support (SupportBatch46.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok43 (by rfl) (by rfl))⟩,
  ⟨12639, .support (SupportBatch46.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok44 (by rfl) (by rfl))⟩,
  ⟨12640, .support (SupportBatch46.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok44 (by rfl) (by rfl))⟩,
  ⟨12647, .support (SupportBatch46.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok44 (by rfl) (by rfl))⟩,
  ⟨12649, .support (SupportBatch46.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok44 (by rfl) (by rfl))⟩,
  ⟨12650, .support (SupportBatch46.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok45 (by rfl) (by rfl))⟩,
  ⟨12651, .support (SupportBatch46.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok45 (by rfl) (by rfl))⟩,
  ⟨12653, .support (SupportBatch46.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok45 (by rfl) (by rfl))⟩,
  ⟨12655, .support (SupportBatch46.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok45 (by rfl) (by rfl))⟩,
  ⟨12660, .support (SupportBatch46.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block218.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block218.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes218
