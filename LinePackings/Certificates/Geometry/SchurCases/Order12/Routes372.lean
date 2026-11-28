module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block372
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch73

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes372
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20575, .support (SupportBatch73.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok30 (by rfl) (by rfl))⟩,
  ⟨20576, .support (SupportBatch73.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok31 (by rfl) (by rfl))⟩,
  ⟨20577, .support (SupportBatch73.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok31 (by rfl) (by rfl))⟩,
  ⟨20581, .support (SupportBatch73.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok31 (by rfl) (by rfl))⟩,
  ⟨20584, .support (SupportBatch73.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok32 (by rfl) (by rfl))⟩,
  ⟨20586, .support (SupportBatch73.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok32 (by rfl) (by rfl))⟩,
  ⟨20587, .support (SupportBatch73.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok32 (by rfl) (by rfl))⟩,
  ⟨20588, .support (SupportBatch73.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok33 (by rfl) (by rfl))⟩,
  ⟨20589, .support (SupportBatch73.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok33 (by rfl) (by rfl))⟩,
  ⟨20590, .support (SupportBatch73.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok33 (by rfl) (by rfl))⟩,
  ⟨20591, .support (SupportBatch73.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok33 (by rfl) (by rfl))⟩,
  ⟨20592, .support (SupportBatch73.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok34 (by rfl) (by rfl))⟩,
  ⟨20593, .support (SupportBatch73.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok34 (by rfl) (by rfl))⟩,
  ⟨20594, .support (SupportBatch73.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok34 (by rfl) (by rfl))⟩,
  ⟨20595, .support (SupportBatch73.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok34 (by rfl) (by rfl))⟩,
  ⟨20596, .support (SupportBatch73.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok35 (by rfl) (by rfl))⟩,
  ⟨20598, .support (SupportBatch73.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok35 (by rfl) (by rfl))⟩,
  ⟨20599, .support (SupportBatch73.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok35 (by rfl) (by rfl))⟩,
  ⟨20603, .support (SupportBatch73.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok35 (by rfl) (by rfl))⟩,
  ⟨20605, .support (SupportBatch73.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok36 (by rfl) (by rfl))⟩,
  ⟨20608, .support (SupportBatch73.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok36 (by rfl) (by rfl))⟩,
  ⟨20612, .support (SupportBatch73.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok36 (by rfl) (by rfl))⟩,
  ⟨20613, .support (SupportBatch73.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok36 (by rfl) (by rfl))⟩,
  ⟨20614, .support (SupportBatch73.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok37 (by rfl) (by rfl))⟩,
  ⟨20615, .support (SupportBatch73.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok37 (by rfl) (by rfl))⟩,
  ⟨20616, .support (SupportBatch73.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok37 (by rfl) (by rfl))⟩,
  ⟨20618, .support (SupportBatch73.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok37 (by rfl) (by rfl))⟩,
  ⟨20619, .support (SupportBatch73.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok38 (by rfl) (by rfl))⟩,
  ⟨20620, .support (SupportBatch73.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok38 (by rfl) (by rfl))⟩,
  ⟨20621, .support (SupportBatch73.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok38 (by rfl) (by rfl))⟩,
  ⟨20623, .support (SupportBatch73.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok38 (by rfl) (by rfl))⟩,
  ⟨20624, .support (SupportBatch73.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok39 (by rfl) (by rfl))⟩,
  ⟨20625, .support (SupportBatch73.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch73.ok39 (by rfl) (by rfl))⟩,
  ⟨20626, .support (SupportBatch73.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch73.ok39 (by rfl) (by rfl))⟩,
  ⟨20628, .support (SupportBatch73.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch73.ok39 (by rfl) (by rfl))⟩,
  ⟨20632, .support (SupportBatch73.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch73.ok40 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block372.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block372.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes372
