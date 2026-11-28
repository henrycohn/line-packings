module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block241
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes241
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13713, .support (SupportBatch50.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok37 (by rfl) (by rfl))⟩,
  ⟨13714, .support (SupportBatch50.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok37 (by rfl) (by rfl))⟩,
  ⟨13716, .support (SupportBatch50.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok38 (by rfl) (by rfl))⟩,
  ⟨13717, .support (SupportBatch50.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok38 (by rfl) (by rfl))⟩,
  ⟨13718, .support (SupportBatch50.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok38 (by rfl) (by rfl))⟩,
  ⟨13719, .support (SupportBatch50.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok38 (by rfl) (by rfl))⟩,
  ⟨13720, .support (SupportBatch50.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok39 (by rfl) (by rfl))⟩,
  ⟨13721, .support (SupportBatch50.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok39 (by rfl) (by rfl))⟩,
  ⟨13722, .support (SupportBatch50.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok39 (by rfl) (by rfl))⟩,
  ⟨13725, .support (SupportBatch50.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok40 (by rfl) (by rfl))⟩,
  ⟨13726, .support (SupportBatch50.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok40 (by rfl) (by rfl))⟩,
  ⟨13729, .support (SupportBatch50.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok40 (by rfl) (by rfl))⟩,
  ⟨13731, .support (SupportBatch50.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok41 (by rfl) (by rfl))⟩,
  ⟨13732, .support (SupportBatch50.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok41 (by rfl) (by rfl))⟩,
  ⟨13733, .support (SupportBatch50.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok41 (by rfl) (by rfl))⟩,
  ⟨13737, .support (SupportBatch50.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok42 (by rfl) (by rfl))⟩,
  ⟨13738, .support (SupportBatch50.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok42 (by rfl) (by rfl))⟩,
  ⟨13739, .support (SupportBatch50.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok43 (by rfl) (by rfl))⟩,
  ⟨13741, .support (SupportBatch50.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok43 (by rfl) (by rfl))⟩,
  ⟨13742, .support (SupportBatch50.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok43 (by rfl) (by rfl))⟩,
  ⟨13743, .support (SupportBatch50.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok43 (by rfl) (by rfl))⟩,
  ⟨13745, .support (SupportBatch50.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok44 (by rfl) (by rfl))⟩,
  ⟨13746, .support (SupportBatch50.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok44 (by rfl) (by rfl))⟩,
  ⟨13757, .support (SupportBatch50.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok46 (by rfl) (by rfl))⟩,
  ⟨13759, .support (SupportBatch50.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok46 (by rfl) (by rfl))⟩,
  ⟨13760, .support (SupportBatch50.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok46 (by rfl) (by rfl))⟩,
  ⟨13761, .support (SupportBatch50.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok46 (by rfl) (by rfl))⟩,
  ⟨13763, .support (SupportBatch50.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok47 (by rfl) (by rfl))⟩,
  ⟨13764, .support (SupportBatch50.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok47 (by rfl) (by rfl))⟩,
  ⟨13765, .support (SupportBatch50.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok47 (by rfl) (by rfl))⟩,
  ⟨13766, .support (SupportBatch50.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok47 (by rfl) (by rfl))⟩,
  ⟨13767, .support (SupportBatch50.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok48 (by rfl) (by rfl))⟩,
  ⟨13768, .support (SupportBatch50.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok48 (by rfl) (by rfl))⟩,
  ⟨13769, .support (SupportBatch50.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok48 (by rfl) (by rfl))⟩,
  ⟨13771, .support (SupportBatch50.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok48 (by rfl) (by rfl))⟩,
  ⟨13772, .support (SupportBatch50.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok49 (by rfl) (by rfl))⟩,
  ⟨13773, .support (SupportBatch50.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok49 (by rfl) (by rfl))⟩,
  ⟨13774, .support (SupportBatch50.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block241.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block241.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes241
