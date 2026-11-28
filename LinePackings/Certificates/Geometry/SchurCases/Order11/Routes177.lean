module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block177
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes177
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨25391, .support (SupportBatch50.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok36 (by rfl) (by rfl))⟩,
  ⟨25392, .support (SupportBatch50.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok36 (by rfl) (by rfl))⟩,
  ⟨25394, .support (SupportBatch50.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok36 (by rfl) (by rfl))⟩,
  ⟨25395, .support (SupportBatch50.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok37 (by rfl) (by rfl))⟩,
  ⟨25398, .support (SupportBatch50.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok37 (by rfl) (by rfl))⟩,
  ⟨25399, .support (SupportBatch50.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok37 (by rfl) (by rfl))⟩,
  ⟨25400, .support (SupportBatch50.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok37 (by rfl) (by rfl))⟩,
  ⟨25401, .support (SupportBatch50.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok38 (by rfl) (by rfl))⟩,
  ⟨25402, .support (SupportBatch50.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok38 (by rfl) (by rfl))⟩,
  ⟨25403, .support (SupportBatch50.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok38 (by rfl) (by rfl))⟩,
  ⟨25405, .support (SupportBatch50.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok38 (by rfl) (by rfl))⟩,
  ⟨25407, .support (SupportBatch50.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok39 (by rfl) (by rfl))⟩,
  ⟨25410, .support (SupportBatch50.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok39 (by rfl) (by rfl))⟩,
  ⟨25414, .support (SupportBatch50.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok39 (by rfl) (by rfl))⟩,
  ⟨25416, .support (SupportBatch50.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok39 (by rfl) (by rfl))⟩,
  ⟨25422, .support (SupportBatch50.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok40 (by rfl) (by rfl))⟩,
  ⟨25423, .support (SupportBatch50.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok40 (by rfl) (by rfl))⟩,
  ⟨25425, .support (SupportBatch50.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok40 (by rfl) (by rfl))⟩,
  ⟨25427, .support (SupportBatch50.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok40 (by rfl) (by rfl))⟩,
  ⟨25430, .support (SupportBatch50.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok41 (by rfl) (by rfl))⟩,
  ⟨25439, .support (SupportBatch50.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok42 (by rfl) (by rfl))⟩,
  ⟨25468, .support (SupportBatch50.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok43 (by rfl) (by rfl))⟩,
  ⟨25469, .support (SupportBatch50.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok44 (by rfl) (by rfl))⟩,
  ⟨25470, .support (SupportBatch50.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok44 (by rfl) (by rfl))⟩,
  ⟨25471, .support (SupportBatch50.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok44 (by rfl) (by rfl))⟩,
  ⟨25472, .support (SupportBatch50.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok44 (by rfl) (by rfl))⟩,
  ⟨25473, .support (SupportBatch50.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok45 (by rfl) (by rfl))⟩,
  ⟨25474, .support (SupportBatch50.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok45 (by rfl) (by rfl))⟩,
  ⟨25475, .support (SupportBatch50.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok45 (by rfl) (by rfl))⟩,
  ⟨25476, .support (SupportBatch50.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok45 (by rfl) (by rfl))⟩,
  ⟨25478, .support (SupportBatch50.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok46 (by rfl) (by rfl))⟩,
  ⟨25479, .support (SupportBatch50.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok46 (by rfl) (by rfl))⟩,
  ⟨25480, .support (SupportBatch50.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok46 (by rfl) (by rfl))⟩,
  ⟨25482, .support (SupportBatch50.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok46 (by rfl) (by rfl))⟩,
  ⟨25483, .support (SupportBatch50.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok47 (by rfl) (by rfl))⟩,
  ⟨25484, .support (SupportBatch50.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok47 (by rfl) (by rfl))⟩,
  ⟨25485, .support (SupportBatch50.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok47 (by rfl) (by rfl))⟩,
  ⟨25486, .support (SupportBatch50.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok47 (by rfl) (by rfl))⟩,
  ⟨25488, .support (SupportBatch50.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok48 (by rfl) (by rfl))⟩,
  ⟨25490, .support (SupportBatch50.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block177.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block177.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes177
