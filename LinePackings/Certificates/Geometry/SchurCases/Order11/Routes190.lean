module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block190
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes190
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨30571, .support (SupportBatch53.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok33 (by rfl) (by rfl))⟩,
  ⟨30577, .support (SupportBatch53.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok33 (by rfl) (by rfl))⟩,
  ⟨30578, .support (SupportBatch53.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok33 (by rfl) (by rfl))⟩,
  ⟨30579, .support (SupportBatch53.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok33 (by rfl) (by rfl))⟩,
  ⟨30580, .support (SupportBatch53.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok34 (by rfl) (by rfl))⟩,
  ⟨30583, .support (SupportBatch53.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok34 (by rfl) (by rfl))⟩,
  ⟨30585, .support (SupportBatch53.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok34 (by rfl) (by rfl))⟩,
  ⟨30586, .support (SupportBatch53.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok34 (by rfl) (by rfl))⟩,
  ⟨30588, .support (SupportBatch53.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok35 (by rfl) (by rfl))⟩,
  ⟨30589, .support (SupportBatch53.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok35 (by rfl) (by rfl))⟩,
  ⟨30590, .support (SupportBatch53.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok35 (by rfl) (by rfl))⟩,
  ⟨30591, .support (SupportBatch53.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok35 (by rfl) (by rfl))⟩,
  ⟨30593, .support (SupportBatch53.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok36 (by rfl) (by rfl))⟩,
  ⟨30594, .support (SupportBatch53.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok36 (by rfl) (by rfl))⟩,
  ⟨30596, .support (SupportBatch53.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok36 (by rfl) (by rfl))⟩,
  ⟨30600, .support (SupportBatch53.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok36 (by rfl) (by rfl))⟩,
  ⟨30602, .support (SupportBatch53.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok37 (by rfl) (by rfl))⟩,
  ⟨30604, .support (SupportBatch53.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok37 (by rfl) (by rfl))⟩,
  ⟨30621, .support (SupportBatch53.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok37 (by rfl) (by rfl))⟩,
  ⟨30641, .support (SupportBatch53.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok37 (by rfl) (by rfl))⟩,
  ⟨30642, .support (SupportBatch53.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok38 (by rfl) (by rfl))⟩,
  ⟨30645, .support (SupportBatch53.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok38 (by rfl) (by rfl))⟩,
  ⟨30647, .support (SupportBatch53.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok38 (by rfl) (by rfl))⟩,
  ⟨30652, .support (SupportBatch53.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok38 (by rfl) (by rfl))⟩,
  ⟨30653, .support (SupportBatch53.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok39 (by rfl) (by rfl))⟩,
  ⟨30655, .support (SupportBatch53.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok39 (by rfl) (by rfl))⟩,
  ⟨30689, .support (SupportBatch53.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok39 (by rfl) (by rfl))⟩,
  ⟨30783, .support (SupportBatch53.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok40 (by rfl) (by rfl))⟩,
  ⟨30784, .support (SupportBatch53.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok40 (by rfl) (by rfl))⟩,
  ⟨30787, .support (SupportBatch53.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok40 (by rfl) (by rfl))⟩,
  ⟨30797, .support (SupportBatch53.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok40 (by rfl) (by rfl))⟩,
  ⟨30803, .support (SupportBatch53.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok41 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block190.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block190.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes190
