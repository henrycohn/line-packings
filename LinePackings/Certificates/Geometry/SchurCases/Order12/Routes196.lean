module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block196
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch42

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes196
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11610, .support (SupportBatch42.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok26 (by rfl) (by rfl))⟩,
  ⟨11611, .support (SupportBatch42.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok27 (by rfl) (by rfl))⟩,
  ⟨11612, .support (SupportBatch42.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok27 (by rfl) (by rfl))⟩,
  ⟨11613, .support (SupportBatch42.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok27 (by rfl) (by rfl))⟩,
  ⟨11614, .support (SupportBatch42.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok27 (by rfl) (by rfl))⟩,
  ⟨11615, .support (SupportBatch42.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok28 (by rfl) (by rfl))⟩,
  ⟨11616, .support (SupportBatch42.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok28 (by rfl) (by rfl))⟩,
  ⟨11617, .support (SupportBatch42.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok28 (by rfl) (by rfl))⟩,
  ⟨11621, .positive (stress1Chunk_sound StressBatch2.ok8 11621 (by decide))⟩,
  ⟨11622, .support (SupportBatch42.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok29 (by rfl) (by rfl))⟩,
  ⟨11623, .support (SupportBatch42.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok29 (by rfl) (by rfl))⟩,
  ⟨11624, .support (SupportBatch42.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok29 (by rfl) (by rfl))⟩,
  ⟨11625, .positive (stress1Chunk_sound StressBatch2.ok8 11625 (by decide))⟩,
  ⟨11626, .support (SupportBatch42.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok29 (by rfl) (by rfl))⟩,
  ⟨11627, .support (SupportBatch42.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok30 (by rfl) (by rfl))⟩,
  ⟨11628, .support (SupportBatch42.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok30 (by rfl) (by rfl))⟩,
  ⟨11629, .support (SupportBatch42.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok30 (by rfl) (by rfl))⟩,
  ⟨11630, .support (SupportBatch42.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok30 (by rfl) (by rfl))⟩,
  ⟨11631, .support (SupportBatch42.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok31 (by rfl) (by rfl))⟩,
  ⟨11632, .support (SupportBatch42.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok31 (by rfl) (by rfl))⟩,
  ⟨11633, .support (SupportBatch42.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok31 (by rfl) (by rfl))⟩,
  ⟨11634, .support (SupportBatch42.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok31 (by rfl) (by rfl))⟩,
  ⟨11635, .support (SupportBatch42.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok32 (by rfl) (by rfl))⟩,
  ⟨11636, .support (SupportBatch42.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok32 (by rfl) (by rfl))⟩,
  ⟨11637, .support (SupportBatch42.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok32 (by rfl) (by rfl))⟩,
  ⟨11638, .support (SupportBatch42.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok32 (by rfl) (by rfl))⟩,
  ⟨11639, .support (SupportBatch42.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok33 (by rfl) (by rfl))⟩,
  ⟨11640, .positive (stress1Chunk_sound StressBatch2.ok8 11640 (by decide))⟩,
  ⟨11641, .support (SupportBatch42.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok33 (by rfl) (by rfl))⟩,
  ⟨11642, .support (SupportBatch42.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok33 (by rfl) (by rfl))⟩,
  ⟨11643, .positive (stress1Chunk_sound StressBatch2.ok8 11643 (by decide))⟩,
  ⟨11644, .positive (stress1Chunk_sound StressBatch2.ok8 11644 (by decide))⟩,
  ⟨11645, .support (SupportBatch42.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok33 (by rfl) (by rfl))⟩,
  ⟨11646, .support (SupportBatch42.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok34 (by rfl) (by rfl))⟩,
  ⟨11647, .support (SupportBatch42.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok34 (by rfl) (by rfl))⟩,
  ⟨11648, .support (SupportBatch42.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok34 (by rfl) (by rfl))⟩,
  ⟨11649, .support (SupportBatch42.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok34 (by rfl) (by rfl))⟩,
  ⟨11650, .support (SupportBatch42.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok35 (by rfl) (by rfl))⟩,
  ⟨11651, .support (SupportBatch42.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok35 (by rfl) (by rfl))⟩,
  ⟨11652, .support (SupportBatch42.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok35 (by rfl) (by rfl))⟩,
  ⟨11653, .positive (stress1Chunk_sound StressBatch2.ok9 11653 (by decide))⟩,
  ⟨11655, .support (SupportBatch42.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok36 (by rfl) (by rfl))⟩,
  ⟨11656, .support (SupportBatch42.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok36 (by rfl) (by rfl))⟩,
  ⟨11657, .support (SupportBatch42.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok36 (by rfl) (by rfl))⟩,
  ⟨11658, .support (SupportBatch42.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok36 (by rfl) (by rfl))⟩,
  ⟨11659, .positive (stress1Chunk_sound StressBatch2.ok9 11659 (by decide))⟩,
  ⟨11660, .positive (stress1Chunk_sound StressBatch2.ok9 11660 (by decide))⟩,
  ⟨11661, .support (SupportBatch42.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok37 (by rfl) (by rfl))⟩,
  ⟨11662, .positive (stress1Chunk_sound StressBatch2.ok9 11662 (by decide))⟩,
  ⟨11664, .positive (stress1Chunk_sound StressBatch2.ok9 11664 (by decide))⟩,
  ⟨11665, .support (SupportBatch42.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok37 (by rfl) (by rfl))⟩,
  ⟨11666, .support (SupportBatch42.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok37 (by rfl) (by rfl))⟩,
  ⟨11667, .positive (stress1Chunk_sound StressBatch2.ok9 11667 (by decide))⟩,
  ⟨11668, .positive (stress1Chunk_sound StressBatch2.ok9 11668 (by decide))⟩,
  ⟨11669, .support (SupportBatch42.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok38 (by rfl) (by rfl))⟩,
  ⟨11670, .support (SupportBatch42.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok38 (by rfl) (by rfl))⟩,
  ⟨11671, .positive (stress1Chunk_sound StressBatch2.ok9 11671 (by decide))⟩,
  ⟨11672, .positive (stress1Chunk_sound StressBatch2.ok9 11672 (by decide))⟩,
  ⟨11673, .positive (stress1Chunk_sound StressBatch2.ok9 11673 (by decide))⟩,
  ⟨11674, .positive (stress1Chunk_sound StressBatch2.ok9 11674 (by decide))⟩,
  ⟨11675, .support (SupportBatch42.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok38 (by rfl) (by rfl))⟩,
  ⟨11676, .support (SupportBatch42.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok38 (by rfl) (by rfl))⟩,
  ⟨11677, .positive (stress1Chunk_sound StressBatch2.ok9 11677 (by decide))⟩,
  ⟨11678, .support (SupportBatch42.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok39 (by rfl) (by rfl))⟩,
  ⟨11679, .support (SupportBatch42.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok39 (by rfl) (by rfl))⟩,
  ⟨11680, .support (SupportBatch42.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok39 (by rfl) (by rfl))⟩,
  ⟨11681, .support (SupportBatch42.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok39 (by rfl) (by rfl))⟩,
  ⟨11682, .support (SupportBatch42.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok40 (by rfl) (by rfl))⟩,
  ⟨11683, .support (SupportBatch42.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok40 (by rfl) (by rfl))⟩,
  ⟨11684, .support (SupportBatch42.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok40 (by rfl) (by rfl))⟩,
  ⟨11685, .support (SupportBatch42.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok40 (by rfl) (by rfl))⟩,
  ⟨11687, .support (SupportBatch42.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok41 (by rfl) (by rfl))⟩,
  ⟨11688, .support (SupportBatch42.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok41 (by rfl) (by rfl))⟩,
  ⟨11689, .support (SupportBatch42.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok41 (by rfl) (by rfl))⟩,
  ⟨11690, .support (SupportBatch42.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok41 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block196.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block196.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes196
