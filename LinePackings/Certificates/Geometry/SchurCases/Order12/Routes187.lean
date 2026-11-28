module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block187
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes187
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11151, .support (SupportBatch40.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok34 (by rfl) (by rfl))⟩,
  ⟨11152, .support (SupportBatch40.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok35 (by rfl) (by rfl))⟩,
  ⟨11153, .support (SupportBatch40.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok35 (by rfl) (by rfl))⟩,
  ⟨11158, .support (SupportBatch40.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok36 (by rfl) (by rfl))⟩,
  ⟨11159, .support (SupportBatch40.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok36 (by rfl) (by rfl))⟩,
  ⟨11161, .support (SupportBatch40.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok37 (by rfl) (by rfl))⟩,
  ⟨11162, .support (SupportBatch40.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok37 (by rfl) (by rfl))⟩,
  ⟨11163, .support (SupportBatch40.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok37 (by rfl) (by rfl))⟩,
  ⟨11164, .support (SupportBatch40.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok37 (by rfl) (by rfl))⟩,
  ⟨11165, .support (SupportBatch40.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok38 (by rfl) (by rfl))⟩,
  ⟨11166, .support (SupportBatch40.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok38 (by rfl) (by rfl))⟩,
  ⟨11168, .support (SupportBatch40.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok38 (by rfl) (by rfl))⟩,
  ⟨11169, .support (SupportBatch40.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok38 (by rfl) (by rfl))⟩,
  ⟨11177, .support (SupportBatch40.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok40 (by rfl) (by rfl))⟩,
  ⟨11178, .support (SupportBatch40.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok40 (by rfl) (by rfl))⟩,
  ⟨11179, .support (SupportBatch40.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok41 (by rfl) (by rfl))⟩,
  ⟨11180, .support (SupportBatch40.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok41 (by rfl) (by rfl))⟩,
  ⟨11182, .support (SupportBatch40.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok41 (by rfl) (by rfl))⟩,
  ⟨11183, .support (SupportBatch40.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok41 (by rfl) (by rfl))⟩,
  ⟨11184, .support (SupportBatch40.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok42 (by rfl) (by rfl))⟩,
  ⟨11189, .support (SupportBatch40.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok42 (by rfl) (by rfl))⟩,
  ⟨11190, .support (SupportBatch40.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok42 (by rfl) (by rfl))⟩,
  ⟨11191, .support (SupportBatch40.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block187.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block187.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes187
