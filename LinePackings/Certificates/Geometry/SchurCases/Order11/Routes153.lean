module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block153
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch45
public import LinePackings.Certificates.Cases.Order11.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes153
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨22266, .support (SupportBatch45.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok47 (by rfl) (by rfl))⟩,
  ⟨22274, .support (SupportBatch45.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok47 (by rfl) (by rfl))⟩,
  ⟨22277, .support (SupportBatch45.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok47 (by rfl) (by rfl))⟩,
  ⟨22280, .support (SupportBatch45.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok48 (by rfl) (by rfl))⟩,
  ⟨22283, .support (SupportBatch45.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok48 (by rfl) (by rfl))⟩,
  ⟨22302, .support (SupportBatch45.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok48 (by rfl) (by rfl))⟩,
  ⟨22306, .support (SupportBatch45.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok48 (by rfl) (by rfl))⟩,
  ⟨22308, .support (SupportBatch45.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok49 (by rfl) (by rfl))⟩,
  ⟨22320, .support (SupportBatch45.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok49 (by rfl) (by rfl))⟩,
  ⟨22327, .support (SupportBatch45.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok49 (by rfl) (by rfl))⟩,
  ⟨22331, .support (SupportBatch45.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok49 (by rfl) (by rfl))⟩,
  ⟨22335, .support (SupportBatch46.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok0 (by rfl) (by rfl))⟩,
  ⟨22386, .support (SupportBatch46.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok0 (by rfl) (by rfl))⟩,
  ⟨22388, .support (SupportBatch46.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok0 (by rfl) (by rfl))⟩,
  ⟨22390, .support (SupportBatch46.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok0 (by rfl) (by rfl))⟩,
  ⟨22391, .support (SupportBatch46.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok1 (by rfl) (by rfl))⟩,
  ⟨22394, .support (SupportBatch46.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok1 (by rfl) (by rfl))⟩,
  ⟨22408, .support (SupportBatch46.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok1 (by rfl) (by rfl))⟩,
  ⟨22412, .support (SupportBatch46.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok1 (by rfl) (by rfl))⟩,
  ⟨22421, .support (SupportBatch46.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok2 (by rfl) (by rfl))⟩,
  ⟨22423, .support (SupportBatch46.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok2 (by rfl) (by rfl))⟩,
  ⟨22437, .support (SupportBatch46.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok2 (by rfl) (by rfl))⟩,
  ⟨22650, .support (SupportBatch46.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok2 (by rfl) (by rfl))⟩,
  ⟨22659, .support (SupportBatch46.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok3 (by rfl) (by rfl))⟩,
  ⟨22661, .support (SupportBatch46.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok3 (by rfl) (by rfl))⟩,
  ⟨22663, .support (SupportBatch46.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok3 (by rfl) (by rfl))⟩,
  ⟨22668, .support (SupportBatch46.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok4 (by rfl) (by rfl))⟩,
  ⟨22669, .support (SupportBatch46.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok4 (by rfl) (by rfl))⟩,
  ⟨22674, .support (SupportBatch46.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok4 (by rfl) (by rfl))⟩,
  ⟨22679, .support (SupportBatch46.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok4 (by rfl) (by rfl))⟩,
  ⟨22683, .support (SupportBatch46.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok5 (by rfl) (by rfl))⟩,
  ⟨22688, .support (SupportBatch46.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok5 (by rfl) (by rfl))⟩,
  ⟨22691, .support (SupportBatch46.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block153.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block153.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes153
