module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block105
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes105
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15798, .support (SupportBatch33.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok34 (by rfl) (by rfl))⟩,
  ⟨15799, .support (SupportBatch33.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok34 (by rfl) (by rfl))⟩,
  ⟨15800, .support (SupportBatch33.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok35 (by rfl) (by rfl))⟩,
  ⟨15803, .support (SupportBatch33.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok35 (by rfl) (by rfl))⟩,
  ⟨15804, .support (SupportBatch33.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok35 (by rfl) (by rfl))⟩,
  ⟨15805, .support (SupportBatch33.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok35 (by rfl) (by rfl))⟩,
  ⟨15806, .support (SupportBatch33.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok36 (by rfl) (by rfl))⟩,
  ⟨15807, .support (SupportBatch33.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok36 (by rfl) (by rfl))⟩,
  ⟨15808, .support (SupportBatch33.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok36 (by rfl) (by rfl))⟩,
  ⟨15809, .support (SupportBatch33.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok36 (by rfl) (by rfl))⟩,
  ⟨15811, .support (SupportBatch33.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok37 (by rfl) (by rfl))⟩,
  ⟨15814, .support (SupportBatch33.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok37 (by rfl) (by rfl))⟩,
  ⟨15815, .support (SupportBatch33.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok37 (by rfl) (by rfl))⟩,
  ⟨15817, .support (SupportBatch33.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok37 (by rfl) (by rfl))⟩,
  ⟨15818, .support (SupportBatch33.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok38 (by rfl) (by rfl))⟩,
  ⟨15828, .support (SupportBatch33.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok38 (by rfl) (by rfl))⟩,
  ⟨15829, .support (SupportBatch33.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok38 (by rfl) (by rfl))⟩,
  ⟨15830, .support (SupportBatch33.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok38 (by rfl) (by rfl))⟩,
  ⟨15832, .support (SupportBatch33.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok39 (by rfl) (by rfl))⟩,
  ⟨15835, .support (SupportBatch33.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok39 (by rfl) (by rfl))⟩,
  ⟨15839, .support (SupportBatch33.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok39 (by rfl) (by rfl))⟩,
  ⟨15840, .support (SupportBatch33.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok39 (by rfl) (by rfl))⟩,
  ⟨15845, .support (SupportBatch33.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok40 (by rfl) (by rfl))⟩,
  ⟨15848, .support (SupportBatch33.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok40 (by rfl) (by rfl))⟩,
  ⟨15849, .support (SupportBatch33.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok40 (by rfl) (by rfl))⟩,
  ⟨15851, .support (SupportBatch33.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok41 (by rfl) (by rfl))⟩,
  ⟨15852, .support (SupportBatch33.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok41 (by rfl) (by rfl))⟩,
  ⟨15853, .support (SupportBatch33.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok41 (by rfl) (by rfl))⟩,
  ⟨15854, .support (SupportBatch33.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok41 (by rfl) (by rfl))⟩,
  ⟨15855, .support (SupportBatch33.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok42 (by rfl) (by rfl))⟩,
  ⟨15856, .support (SupportBatch33.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok42 (by rfl) (by rfl))⟩,
  ⟨15858, .support (SupportBatch33.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok42 (by rfl) (by rfl))⟩,
  ⟨15860, .support (SupportBatch33.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok42 (by rfl) (by rfl))⟩,
  ⟨15861, .support (SupportBatch33.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok43 (by rfl) (by rfl))⟩,
  ⟨15863, .support (SupportBatch33.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok43 (by rfl) (by rfl))⟩,
  ⟨15864, .support (SupportBatch33.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok43 (by rfl) (by rfl))⟩,
  ⟨15866, .support (SupportBatch33.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok43 (by rfl) (by rfl))⟩,
  ⟨15867, .support (SupportBatch33.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok44 (by rfl) (by rfl))⟩,
  ⟨15870, .support (SupportBatch33.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok44 (by rfl) (by rfl))⟩,
  ⟨15872, .support (SupportBatch33.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok44 (by rfl) (by rfl))⟩,
  ⟨15873, .support (SupportBatch33.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok44 (by rfl) (by rfl))⟩,
  ⟨15875, .support (SupportBatch33.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok45 (by rfl) (by rfl))⟩,
  ⟨15877, .support (SupportBatch33.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok45 (by rfl) (by rfl))⟩,
  ⟨15879, .support (SupportBatch33.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok46 (by rfl) (by rfl))⟩,
  ⟨15880, .support (SupportBatch33.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok46 (by rfl) (by rfl))⟩,
  ⟨15881, .support (SupportBatch33.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok46 (by rfl) (by rfl))⟩,
  ⟨15882, .support (SupportBatch33.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok46 (by rfl) (by rfl))⟩,
  ⟨15883, .support (SupportBatch33.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok47 (by rfl) (by rfl))⟩,
  ⟨15884, .support (SupportBatch33.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok47 (by rfl) (by rfl))⟩,
  ⟨15885, .support (SupportBatch33.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok47 (by rfl) (by rfl))⟩,
  ⟨15886, .support (SupportBatch33.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok47 (by rfl) (by rfl))⟩,
  ⟨15887, .support (SupportBatch33.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok48 (by rfl) (by rfl))⟩,
  ⟨15888, .support (SupportBatch33.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block105.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block105.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes105
