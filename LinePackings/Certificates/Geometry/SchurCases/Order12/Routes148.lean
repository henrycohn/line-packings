module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block148
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes148
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9431, .support (SupportBatch33.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok39 (by rfl) (by rfl))⟩,
  ⟨9432, .support (SupportBatch33.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok40 (by rfl) (by rfl))⟩,
  ⟨9433, .support (SupportBatch33.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok40 (by rfl) (by rfl))⟩,
  ⟨9434, .support (SupportBatch33.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok40 (by rfl) (by rfl))⟩,
  ⟨9435, .support (SupportBatch33.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok40 (by rfl) (by rfl))⟩,
  ⟨9436, .support (SupportBatch33.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok41 (by rfl) (by rfl))⟩,
  ⟨9437, .support (SupportBatch33.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok41 (by rfl) (by rfl))⟩,
  ⟨9438, .support (SupportBatch33.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok41 (by rfl) (by rfl))⟩,
  ⟨9439, .support (SupportBatch33.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok41 (by rfl) (by rfl))⟩,
  ⟨9440, .support (SupportBatch33.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok42 (by rfl) (by rfl))⟩,
  ⟨9441, .support (SupportBatch33.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok42 (by rfl) (by rfl))⟩,
  ⟨9442, .support (SupportBatch33.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok42 (by rfl) (by rfl))⟩,
  ⟨9443, .support (SupportBatch33.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok42 (by rfl) (by rfl))⟩,
  ⟨9444, .support (SupportBatch33.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok43 (by rfl) (by rfl))⟩,
  ⟨9446, .support (SupportBatch33.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok43 (by rfl) (by rfl))⟩,
  ⟨9448, .support (SupportBatch33.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok44 (by rfl) (by rfl))⟩,
  ⟨9449, .support (SupportBatch33.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok44 (by rfl) (by rfl))⟩,
  ⟨9450, .support (SupportBatch33.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok44 (by rfl) (by rfl))⟩,
  ⟨9451, .positive (stress1Chunk_sound StressBatch2.ok6 9451 (by decide))⟩,
  ⟨9452, .support (SupportBatch33.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok44 (by rfl) (by rfl))⟩,
  ⟨9453, .support (SupportBatch33.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok45 (by rfl) (by rfl))⟩,
  ⟨9454, .support (SupportBatch33.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok45 (by rfl) (by rfl))⟩,
  ⟨9455, .positive (stress1Chunk_sound StressBatch2.ok6 9455 (by decide))⟩,
  ⟨9458, .support (SupportBatch33.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok46 (by rfl) (by rfl))⟩,
  ⟨9459, .support (SupportBatch33.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok46 (by rfl) (by rfl))⟩,
  ⟨9460, .support (SupportBatch33.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok46 (by rfl) (by rfl))⟩,
  ⟨9461, .support (SupportBatch33.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok46 (by rfl) (by rfl))⟩,
  ⟨9463, .support (SupportBatch33.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok47 (by rfl) (by rfl))⟩,
  ⟨9464, .support (SupportBatch33.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok47 (by rfl) (by rfl))⟩,
  ⟨9466, .support (SupportBatch33.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok47 (by rfl) (by rfl))⟩,
  ⟨9467, .support (SupportBatch33.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok48 (by rfl) (by rfl))⟩,
  ⟨9468, .support (SupportBatch33.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok48 (by rfl) (by rfl))⟩,
  ⟨9469, .support (SupportBatch33.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok48 (by rfl) (by rfl))⟩,
  ⟨9470, .support (SupportBatch33.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok48 (by rfl) (by rfl))⟩,
  ⟨9471, .support (SupportBatch33.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok49 (by rfl) (by rfl))⟩,
  ⟨9472, .positive (stress1Chunk_sound StressBatch2.ok6 9472 (by decide))⟩,
  ⟨9473, .support (SupportBatch33.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok49 (by rfl) (by rfl))⟩,
  ⟨9474, .support (SupportBatch33.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block148.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block148.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes148
