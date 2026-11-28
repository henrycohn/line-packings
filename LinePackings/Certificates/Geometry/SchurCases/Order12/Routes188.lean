module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block188
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes188
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11193, .support (SupportBatch40.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok43 (by rfl) (by rfl))⟩,
  ⟨11194, .support (SupportBatch40.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok43 (by rfl) (by rfl))⟩,
  ⟨11195, .support (SupportBatch40.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok43 (by rfl) (by rfl))⟩,
  ⟨11196, .support (SupportBatch40.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok43 (by rfl) (by rfl))⟩,
  ⟨11197, .support (SupportBatch40.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok44 (by rfl) (by rfl))⟩,
  ⟨11199, .support (SupportBatch40.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok44 (by rfl) (by rfl))⟩,
  ⟨11200, .support (SupportBatch40.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok44 (by rfl) (by rfl))⟩,
  ⟨11201, .support (SupportBatch40.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok44 (by rfl) (by rfl))⟩,
  ⟨11202, .support (SupportBatch40.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok45 (by rfl) (by rfl))⟩,
  ⟨11204, .support (SupportBatch40.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok45 (by rfl) (by rfl))⟩,
  ⟨11205, .support (SupportBatch40.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok45 (by rfl) (by rfl))⟩,
  ⟨11206, .support (SupportBatch40.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok45 (by rfl) (by rfl))⟩,
  ⟨11207, .support (SupportBatch40.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok46 (by rfl) (by rfl))⟩,
  ⟨11209, .support (SupportBatch40.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok46 (by rfl) (by rfl))⟩,
  ⟨11213, .support (SupportBatch40.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok46 (by rfl) (by rfl))⟩,
  ⟨11215, .support (SupportBatch40.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok46 (by rfl) (by rfl))⟩,
  ⟨11216, .support (SupportBatch40.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok47 (by rfl) (by rfl))⟩,
  ⟨11225, .support (SupportBatch40.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok47 (by rfl) (by rfl))⟩,
  ⟨11227, .support (SupportBatch40.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok47 (by rfl) (by rfl))⟩,
  ⟨11229, .support (SupportBatch40.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok48 (by rfl) (by rfl))⟩,
  ⟨11230, .support (SupportBatch40.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok48 (by rfl) (by rfl))⟩,
  ⟨11233, .support (SupportBatch40.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block188.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block188.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes188
