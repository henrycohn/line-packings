module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block75
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch24

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes75
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11679, .support (SupportBatch24.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok26 (by rfl) (by rfl))⟩,
  ⟨11680, .support (SupportBatch24.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok26 (by rfl) (by rfl))⟩,
  ⟨11691, .support (SupportBatch24.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok27 (by rfl) (by rfl))⟩,
  ⟨11692, .support (SupportBatch24.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok27 (by rfl) (by rfl))⟩,
  ⟨11694, .support (SupportBatch24.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok27 (by rfl) (by rfl))⟩,
  ⟨11698, .support (SupportBatch24.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok27 (by rfl) (by rfl))⟩,
  ⟨11701, .support (SupportBatch24.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok28 (by rfl) (by rfl))⟩,
  ⟨11702, .positive (stress1Chunk_sound StressBatch1.ok11 11702 (by decide))⟩,
  ⟨11703, .support (SupportBatch24.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok28 (by rfl) (by rfl))⟩,
  ⟨11704, .support (SupportBatch24.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok28 (by rfl) (by rfl))⟩,
  ⟨11707, .support (SupportBatch24.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok28 (by rfl) (by rfl))⟩,
  ⟨11708, .positive (stress1Chunk_sound StressBatch1.ok11 11708 (by decide))⟩,
  ⟨11709, .positive (stress1Chunk_sound StressBatch1.ok11 11709 (by decide))⟩,
  ⟨11710, .support (SupportBatch24.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok29 (by rfl) (by rfl))⟩,
  ⟨11711, .support (SupportBatch24.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok29 (by rfl) (by rfl))⟩,
  ⟨11712, .support (SupportBatch24.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok29 (by rfl) (by rfl))⟩,
  ⟨11713, .support (SupportBatch24.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok29 (by rfl) (by rfl))⟩,
  ⟨11720, .support (SupportBatch24.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok30 (by rfl) (by rfl))⟩,
  ⟨11721, .support (SupportBatch24.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok30 (by rfl) (by rfl))⟩,
  ⟨11722, .support (SupportBatch24.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok30 (by rfl) (by rfl))⟩,
  ⟨11724, .support (SupportBatch24.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok30 (by rfl) (by rfl))⟩,
  ⟨11725, .support (SupportBatch24.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok31 (by rfl) (by rfl))⟩,
  ⟨11727, .support (SupportBatch24.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok31 (by rfl) (by rfl))⟩,
  ⟨11728, .positive (stress1Chunk_sound StressBatch1.ok11 11728 (by decide))⟩,
  ⟨11729, .support (SupportBatch24.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok31 (by rfl) (by rfl))⟩,
  ⟨11731, .support (SupportBatch24.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok31 (by rfl) (by rfl))⟩,
  ⟨11732, .support (SupportBatch24.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok32 (by rfl) (by rfl))⟩,
  ⟨11734, .support (SupportBatch24.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok32 (by rfl) (by rfl))⟩,
  ⟨11736, .support (SupportBatch24.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok32 (by rfl) (by rfl))⟩,
  ⟨11740, .positive (stress1Chunk_sound StressBatch1.ok11 11740 (by decide))⟩,
  ⟨11741, .support (SupportBatch24.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok32 (by rfl) (by rfl))⟩,
  ⟨11742, .positive (stress1Chunk_sound StressBatch1.ok11 11742 (by decide))⟩,
  ⟨11743, .support (SupportBatch24.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok33 (by rfl) (by rfl))⟩,
  ⟨11745, .positive (stress1Chunk_sound StressBatch1.ok11 11745 (by decide))⟩,
  ⟨11746, .support (SupportBatch24.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok33 (by rfl) (by rfl))⟩,
  ⟨11748, .support (SupportBatch24.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok33 (by rfl) (by rfl))⟩,
  ⟨11751, .support (SupportBatch24.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok33 (by rfl) (by rfl))⟩,
  ⟨11754, .support (SupportBatch24.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok34 (by rfl) (by rfl))⟩,
  ⟨11761, .support (SupportBatch24.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok34 (by rfl) (by rfl))⟩,
  ⟨11762, .support (SupportBatch24.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok34 (by rfl) (by rfl))⟩,
  ⟨11764, .support (SupportBatch24.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok35 (by rfl) (by rfl))⟩,
  ⟨11765, .support (SupportBatch24.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok35 (by rfl) (by rfl))⟩,
  ⟨11767, .support (SupportBatch24.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok35 (by rfl) (by rfl))⟩,
  ⟨11768, .support (SupportBatch24.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok35 (by rfl) (by rfl))⟩,
  ⟨11770, .support (SupportBatch24.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok36 (by rfl) (by rfl))⟩,
  ⟨11772, .support (SupportBatch24.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok36 (by rfl) (by rfl))⟩,
  ⟨11775, .support (SupportBatch24.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok36 (by rfl) (by rfl))⟩,
  ⟨11776, .support (SupportBatch24.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok36 (by rfl) (by rfl))⟩,
  ⟨11777, .support (SupportBatch24.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok37 (by rfl) (by rfl))⟩,
  ⟨11778, .support (SupportBatch24.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok37 (by rfl) (by rfl))⟩,
  ⟨11782, .support (SupportBatch24.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok37 (by rfl) (by rfl))⟩,
  ⟨11783, .support (SupportBatch24.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok38 (by rfl) (by rfl))⟩,
  ⟨11784, .support (SupportBatch24.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok38 (by rfl) (by rfl))⟩,
  ⟨11785, .support (SupportBatch24.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok38 (by rfl) (by rfl))⟩,
  ⟨11786, .support (SupportBatch24.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok38 (by rfl) (by rfl))⟩,
  ⟨11790, .support (SupportBatch24.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok39 (by rfl) (by rfl))⟩,
  ⟨11793, .positive (stress1Chunk_sound StressBatch1.ok12 11793 (by decide))⟩,
  ⟨11794, .support (SupportBatch24.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok39 (by rfl) (by rfl))⟩,
  ⟨11795, .support (SupportBatch24.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok39 (by rfl) (by rfl))⟩,
  ⟨11796, .support (SupportBatch24.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok39 (by rfl) (by rfl))⟩,
  ⟨11797, .support (SupportBatch24.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok40 (by rfl) (by rfl))⟩,
  ⟨11800, .support (SupportBatch24.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok40 (by rfl) (by rfl))⟩,
  ⟨11801, .support (SupportBatch24.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok40 (by rfl) (by rfl))⟩,
  ⟨11803, .support (SupportBatch24.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok40 (by rfl) (by rfl))⟩,
  ⟨11804, .support (SupportBatch24.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok41 (by rfl) (by rfl))⟩,
  ⟨11806, .support (SupportBatch24.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok41 (by rfl) (by rfl))⟩,
  ⟨11807, .support (SupportBatch24.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok41 (by rfl) (by rfl))⟩,
  ⟨11810, .support (SupportBatch24.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok41 (by rfl) (by rfl))⟩,
  ⟨11813, .support (SupportBatch24.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok42 (by rfl) (by rfl))⟩,
  ⟨11814, .support (SupportBatch24.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok42 (by rfl) (by rfl))⟩,
  ⟨11815, .support (SupportBatch24.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok42 (by rfl) (by rfl))⟩,
  ⟨11816, .support (SupportBatch24.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok42 (by rfl) (by rfl))⟩,
  ⟨11818, .positive (stress1Chunk_sound StressBatch1.ok12 11818 (by decide))⟩,
  ⟨11819, .support (SupportBatch24.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block75.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block75.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes75
