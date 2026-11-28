module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block9
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes9
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨717, .support (SupportBatch2.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok38 (by rfl) (by rfl))⟩,
  ⟨718, .support (SupportBatch2.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok38 (by rfl) (by rfl))⟩,
  ⟨719, .support (SupportBatch2.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok38 (by rfl) (by rfl))⟩,
  ⟨720, .support (SupportBatch2.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨721, .support (SupportBatch2.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨722, .support (SupportBatch2.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨725, .support (SupportBatch2.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨726, .support (SupportBatch2.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨727, .support (SupportBatch2.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨728, .support (SupportBatch2.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨729, .support (SupportBatch2.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨731, .support (SupportBatch2.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨732, .support (SupportBatch2.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨734, .support (SupportBatch2.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨735, .support (SupportBatch2.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨736, .support (SupportBatch2.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨737, .support (SupportBatch2.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨738, .support (SupportBatch2.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨740, .support (SupportBatch2.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨741, .support (SupportBatch2.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨746, .support (SupportBatch2.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨747, .support (SupportBatch2.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨748, .support (SupportBatch2.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨750, .support (SupportBatch2.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨751, .support (SupportBatch2.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨753, .support (SupportBatch2.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨754, .support (SupportBatch2.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨755, .support (SupportBatch2.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨756, .support (SupportBatch2.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨758, .support (SupportBatch2.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨760, .support (SupportBatch2.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨761, .positive (stress1Chunk_sound StressBatch0.ok5 761 (by decide))⟩,
  ⟨762, .support (SupportBatch2.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨764, .support (SupportBatch2.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨766, .support (SupportBatch2.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨770, .support (SupportBatch2.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨772, .positive (stress1Chunk_sound StressBatch0.ok5 772 (by decide))⟩,
  ⟨773, .support (SupportBatch2.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨774, .support (SupportBatch2.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨775, .support (SupportBatch2.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨776, .support (SupportBatch2.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨778, .support (SupportBatch2.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨779, .positive (stress1Chunk_sound StressBatch0.ok5 779 (by decide))⟩,
  ⟨780, .support (SupportBatch2.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨781, .positive (stress1Chunk_sound StressBatch0.ok5 781 (by decide))⟩,
  ⟨782, .support (SupportBatch2.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨783, .support (SupportBatch2.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨784, .support (SupportBatch2.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨785, .support (SupportBatch2.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨786, .support (SupportBatch2.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨787, .support (SupportBatch2.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨788, .support (SupportBatch3.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨789, .support (SupportBatch3.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨790, .support (SupportBatch3.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨792, .support (SupportBatch3.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨794, .support (SupportBatch3.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨795, .support (SupportBatch3.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨797, .support (SupportBatch3.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block9.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block9.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes9
