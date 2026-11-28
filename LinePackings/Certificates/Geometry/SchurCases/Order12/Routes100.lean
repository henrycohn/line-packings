module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block100
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch23
public import LinePackings.Certificates.Cases.Order12.SupportBatch24

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes100
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6626, .support (SupportBatch23.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok39 (by rfl) (by rfl))⟩,
  ⟨6628, .support (SupportBatch23.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok39 (by rfl) (by rfl))⟩,
  ⟨6629, .support (SupportBatch23.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok40 (by rfl) (by rfl))⟩,
  ⟨6630, .support (SupportBatch23.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok40 (by rfl) (by rfl))⟩,
  ⟨6631, .support (SupportBatch23.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok40 (by rfl) (by rfl))⟩,
  ⟨6632, .support (SupportBatch23.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok40 (by rfl) (by rfl))⟩,
  ⟨6633, .support (SupportBatch23.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok41 (by rfl) (by rfl))⟩,
  ⟨6634, .support (SupportBatch23.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok41 (by rfl) (by rfl))⟩,
  ⟨6636, .support (SupportBatch23.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok41 (by rfl) (by rfl))⟩,
  ⟨6637, .support (SupportBatch23.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok41 (by rfl) (by rfl))⟩,
  ⟨6638, .support (SupportBatch23.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok42 (by rfl) (by rfl))⟩,
  ⟨6639, .support (SupportBatch23.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok42 (by rfl) (by rfl))⟩,
  ⟨6644, .support (SupportBatch23.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok42 (by rfl) (by rfl))⟩,
  ⟨6649, .support (SupportBatch23.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok42 (by rfl) (by rfl))⟩,
  ⟨6650, .support (SupportBatch23.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok43 (by rfl) (by rfl))⟩,
  ⟨6652, .support (SupportBatch23.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok43 (by rfl) (by rfl))⟩,
  ⟨6653, .support (SupportBatch23.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok43 (by rfl) (by rfl))⟩,
  ⟨6654, .support (SupportBatch23.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok43 (by rfl) (by rfl))⟩,
  ⟨6658, .support (SupportBatch23.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok44 (by rfl) (by rfl))⟩,
  ⟨6659, .support (SupportBatch23.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok44 (by rfl) (by rfl))⟩,
  ⟨6660, .support (SupportBatch23.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok44 (by rfl) (by rfl))⟩,
  ⟨6661, .support (SupportBatch23.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok45 (by rfl) (by rfl))⟩,
  ⟨6662, .support (SupportBatch23.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok45 (by rfl) (by rfl))⟩,
  ⟨6663, .support (SupportBatch23.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok45 (by rfl) (by rfl))⟩,
  ⟨6664, .support (SupportBatch23.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok45 (by rfl) (by rfl))⟩,
  ⟨6665, .support (SupportBatch23.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok46 (by rfl) (by rfl))⟩,
  ⟨6666, .support (SupportBatch23.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok46 (by rfl) (by rfl))⟩,
  ⟨6668, .support (SupportBatch23.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok46 (by rfl) (by rfl))⟩,
  ⟨6670, .support (SupportBatch23.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok47 (by rfl) (by rfl))⟩,
  ⟨6672, .support (SupportBatch23.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok47 (by rfl) (by rfl))⟩,
  ⟨6673, .support (SupportBatch23.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok47 (by rfl) (by rfl))⟩,
  ⟨6674, .support (SupportBatch23.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok48 (by rfl) (by rfl))⟩,
  ⟨6675, .support (SupportBatch23.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok48 (by rfl) (by rfl))⟩,
  ⟨6676, .support (SupportBatch23.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok48 (by rfl) (by rfl))⟩,
  ⟨6677, .support (SupportBatch23.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok48 (by rfl) (by rfl))⟩,
  ⟨6679, .support (SupportBatch23.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok49 (by rfl) (by rfl))⟩,
  ⟨6680, .support (SupportBatch23.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok49 (by rfl) (by rfl))⟩,
  ⟨6681, .support (SupportBatch23.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok49 (by rfl) (by rfl))⟩,
  ⟨6682, .support (SupportBatch23.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok49 (by rfl) (by rfl))⟩,
  ⟨6683, .support (SupportBatch24.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok0 (by rfl) (by rfl))⟩,
  ⟨6684, .support (SupportBatch24.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok0 (by rfl) (by rfl))⟩,
  ⟨6687, .support (SupportBatch24.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok0 (by rfl) (by rfl))⟩,
  ⟨6688, .support (SupportBatch24.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok1 (by rfl) (by rfl))⟩,
  ⟨6689, .support (SupportBatch24.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block100.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block100.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes100
