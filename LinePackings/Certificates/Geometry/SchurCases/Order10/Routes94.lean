module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block94
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes94
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨13005, .support (SupportBatch10.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨13035, .support (SupportBatch10.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨13068, .support (SupportBatch10.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨13069, .support (SupportBatch10.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨13073, .support (SupportBatch10.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨13078, .support (SupportBatch10.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨13082, .support (SupportBatch10.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨13086, .support (SupportBatch10.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨13091, .support (SupportBatch10.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨13093, .support (SupportBatch10.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨13104, .support (SupportBatch10.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨13114, .support (SupportBatch10.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok41 (by rfl) (by rfl))⟩,
  ⟨13123, .support (SupportBatch10.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨13129, .support (SupportBatch10.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨13131, .support (SupportBatch10.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨13132, .support (SupportBatch10.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨13139, .support (SupportBatch10.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨13186, .support (SupportBatch10.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨13195, .support (SupportBatch10.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨13260, .support (SupportBatch10.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨13264, .support (SupportBatch10.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨13356, .support (SupportBatch10.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨13365, .support (SupportBatch10.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨13373, .support (SupportBatch10.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨13379, .support (SupportBatch10.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨13383, .support (SupportBatch10.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨13388, .support (SupportBatch10.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨13391, .support (SupportBatch10.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨13392, .support (SupportBatch10.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block94.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block94.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes94
