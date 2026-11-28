module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block177
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes177
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10643, .support (SupportBatch38.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok39 (by rfl) (by rfl))⟩,
  ⟨10644, .support (SupportBatch38.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok39 (by rfl) (by rfl))⟩,
  ⟨10647, .support (SupportBatch38.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok39 (by rfl) (by rfl))⟩,
  ⟨10649, .support (SupportBatch38.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok39 (by rfl) (by rfl))⟩,
  ⟨10650, .support (SupportBatch38.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok40 (by rfl) (by rfl))⟩,
  ⟨10651, .support (SupportBatch38.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok40 (by rfl) (by rfl))⟩,
  ⟨10654, .support (SupportBatch38.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok40 (by rfl) (by rfl))⟩,
  ⟨10656, .support (SupportBatch38.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok40 (by rfl) (by rfl))⟩,
  ⟨10658, .support (SupportBatch38.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok41 (by rfl) (by rfl))⟩,
  ⟨10659, .support (SupportBatch38.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok41 (by rfl) (by rfl))⟩,
  ⟨10662, .support (SupportBatch38.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok42 (by rfl) (by rfl))⟩,
  ⟨10663, .support (SupportBatch38.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok42 (by rfl) (by rfl))⟩,
  ⟨10664, .support (SupportBatch38.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok42 (by rfl) (by rfl))⟩,
  ⟨10665, .support (SupportBatch38.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok42 (by rfl) (by rfl))⟩,
  ⟨10666, .support (SupportBatch38.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok43 (by rfl) (by rfl))⟩,
  ⟨10667, .support (SupportBatch38.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok43 (by rfl) (by rfl))⟩,
  ⟨10670, .support (SupportBatch38.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok43 (by rfl) (by rfl))⟩,
  ⟨10674, .support (SupportBatch38.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok44 (by rfl) (by rfl))⟩,
  ⟨10675, .support (SupportBatch38.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok44 (by rfl) (by rfl))⟩,
  ⟨10676, .support (SupportBatch38.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok45 (by rfl) (by rfl))⟩,
  ⟨10677, .support (SupportBatch38.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok45 (by rfl) (by rfl))⟩,
  ⟨10680, .support (SupportBatch38.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok46 (by rfl) (by rfl))⟩,
  ⟨10681, .positive (stress1Chunk_sound StressBatch2.ok7 10681 (by decide))⟩,
  ⟨10683, .support (SupportBatch38.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok46 (by rfl) (by rfl))⟩,
  ⟨10684, .support (SupportBatch38.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok46 (by rfl) (by rfl))⟩,
  ⟨10685, .support (SupportBatch38.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok47 (by rfl) (by rfl))⟩,
  ⟨10686, .support (SupportBatch38.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok47 (by rfl) (by rfl))⟩,
  ⟨10687, .support (SupportBatch38.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok47 (by rfl) (by rfl))⟩,
  ⟨10688, .support (SupportBatch38.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok47 (by rfl) (by rfl))⟩,
  ⟨10690, .support (SupportBatch38.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok48 (by rfl) (by rfl))⟩,
  ⟨10691, .support (SupportBatch38.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok48 (by rfl) (by rfl))⟩,
  ⟨10692, .support (SupportBatch38.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block177.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block177.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes177
