module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block117
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes117
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16684, .support (SupportBatch36.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok33 (by rfl) (by rfl))⟩,
  ⟨16685, .support (SupportBatch36.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok33 (by rfl) (by rfl))⟩,
  ⟨16687, .support (SupportBatch36.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok34 (by rfl) (by rfl))⟩,
  ⟨16689, .support (SupportBatch36.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok34 (by rfl) (by rfl))⟩,
  ⟨16690, .support (SupportBatch36.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok34 (by rfl) (by rfl))⟩,
  ⟨16691, .support (SupportBatch36.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok34 (by rfl) (by rfl))⟩,
  ⟨16692, .support (SupportBatch36.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok35 (by rfl) (by rfl))⟩,
  ⟨16693, .support (SupportBatch36.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok35 (by rfl) (by rfl))⟩,
  ⟨16694, .support (SupportBatch36.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok35 (by rfl) (by rfl))⟩,
  ⟨16695, .support (SupportBatch36.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok35 (by rfl) (by rfl))⟩,
  ⟨16696, .support (SupportBatch36.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok36 (by rfl) (by rfl))⟩,
  ⟨16697, .support (SupportBatch36.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok36 (by rfl) (by rfl))⟩,
  ⟨16698, .support (SupportBatch36.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok36 (by rfl) (by rfl))⟩,
  ⟨16699, .support (SupportBatch36.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok36 (by rfl) (by rfl))⟩,
  ⟨16700, .support (SupportBatch36.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok37 (by rfl) (by rfl))⟩,
  ⟨16703, .support (SupportBatch36.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok37 (by rfl) (by rfl))⟩,
  ⟨16705, .support (SupportBatch36.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok37 (by rfl) (by rfl))⟩,
  ⟨16706, .support (SupportBatch36.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok38 (by rfl) (by rfl))⟩,
  ⟨16707, .support (SupportBatch36.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok38 (by rfl) (by rfl))⟩,
  ⟨16708, .support (SupportBatch36.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok38 (by rfl) (by rfl))⟩,
  ⟨16709, .support (SupportBatch36.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok38 (by rfl) (by rfl))⟩,
  ⟨16710, .support (SupportBatch36.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok39 (by rfl) (by rfl))⟩,
  ⟨16712, .support (SupportBatch36.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok39 (by rfl) (by rfl))⟩,
  ⟨16713, .support (SupportBatch36.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok39 (by rfl) (by rfl))⟩,
  ⟨16715, .support (SupportBatch36.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok39 (by rfl) (by rfl))⟩,
  ⟨16716, .support (SupportBatch36.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok40 (by rfl) (by rfl))⟩,
  ⟨16718, .support (SupportBatch36.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok40 (by rfl) (by rfl))⟩,
  ⟨16719, .support (SupportBatch36.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok40 (by rfl) (by rfl))⟩,
  ⟨16720, .support (SupportBatch36.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok40 (by rfl) (by rfl))⟩,
  ⟨16721, .support (SupportBatch36.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok41 (by rfl) (by rfl))⟩,
  ⟨16722, .support (SupportBatch36.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok41 (by rfl) (by rfl))⟩,
  ⟨16723, .support (SupportBatch36.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok41 (by rfl) (by rfl))⟩,
  ⟨16725, .support (SupportBatch36.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok41 (by rfl) (by rfl))⟩,
  ⟨16726, .support (SupportBatch36.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok42 (by rfl) (by rfl))⟩,
  ⟨16728, .support (SupportBatch36.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok42 (by rfl) (by rfl))⟩,
  ⟨16729, .support (SupportBatch36.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok42 (by rfl) (by rfl))⟩,
  ⟨16731, .support (SupportBatch36.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok42 (by rfl) (by rfl))⟩,
  ⟨16735, .support (SupportBatch36.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok43 (by rfl) (by rfl))⟩,
  ⟨16737, .support (SupportBatch36.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok43 (by rfl) (by rfl))⟩,
  ⟨16738, .support (SupportBatch36.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok43 (by rfl) (by rfl))⟩,
  ⟨16739, .support (SupportBatch36.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok43 (by rfl) (by rfl))⟩,
  ⟨16740, .support (SupportBatch36.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok44 (by rfl) (by rfl))⟩,
  ⟨16741, .support (SupportBatch36.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok44 (by rfl) (by rfl))⟩,
  ⟨16742, .support (SupportBatch36.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok44 (by rfl) (by rfl))⟩,
  ⟨16743, .support (SupportBatch36.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block117.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block117.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes117
