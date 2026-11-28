module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block8
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes8
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨643, .positive (stress1Chunk_sound StressBatch0.ok5 643 (by decide))⟩,
  ⟨644, .support (SupportBatch2.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨645, .positive (stress1Chunk_sound StressBatch0.ok5 645 (by decide))⟩,
  ⟨646, .support (SupportBatch2.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨647, .support (SupportBatch2.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨648, .support (SupportBatch2.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨649, .support (SupportBatch2.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨650, .support (SupportBatch2.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨651, .support (SupportBatch2.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨652, .support (SupportBatch2.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨653, .support (SupportBatch2.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨654, .support (SupportBatch2.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨655, .support (SupportBatch2.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨656, .support (SupportBatch2.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨657, .support (SupportBatch2.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨658, .support (SupportBatch2.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨659, .support (SupportBatch2.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨660, .support (SupportBatch2.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨661, .support (SupportBatch2.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨662, .support (SupportBatch2.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨663, .support (SupportBatch2.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨664, .support (SupportBatch2.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨665, .support (SupportBatch2.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨666, .support (SupportBatch2.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨667, .support (SupportBatch2.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨668, .support (SupportBatch2.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨669, .support (SupportBatch2.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨670, .positive (stress1Chunk_sound StressBatch0.ok5 670 (by decide))⟩,
  ⟨671, .positive (stress1Chunk_sound StressBatch0.ok5 671 (by decide))⟩,
  ⟨672, .positive (stress1Chunk_sound StressBatch0.ok5 672 (by decide))⟩,
  ⟨673, .support (SupportBatch2.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨674, .support (SupportBatch2.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨675, .positive (stress1Chunk_sound StressBatch0.ok5 675 (by decide))⟩,
  ⟨676, .support (SupportBatch2.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨677, .support (SupportBatch2.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨678, .support (SupportBatch2.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨679, .support (SupportBatch2.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨680, .support (SupportBatch2.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨681, .positive (stress1Chunk_sound StressBatch0.ok5 681 (by decide))⟩,
  ⟨682, .support (SupportBatch2.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨683, .support (SupportBatch2.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨684, .support (SupportBatch2.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨685, .support (SupportBatch2.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨686, .support (SupportBatch2.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨687, .support (SupportBatch2.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨688, .support (SupportBatch2.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨689, .support (SupportBatch2.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨690, .support (SupportBatch2.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨691, .support (SupportBatch2.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨692, .support (SupportBatch2.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨693, .support (SupportBatch2.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨694, .support (SupportBatch2.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨695, .support (SupportBatch2.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨697, .support (SupportBatch2.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨699, .support (SupportBatch2.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨700, .support (SupportBatch2.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨701, .positive (stress1Chunk_sound StressBatch0.ok5 701 (by decide))⟩,
  ⟨702, .support (SupportBatch2.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨703, .support (SupportBatch2.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨704, .support (SupportBatch2.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨706, .support (SupportBatch2.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨707, .support (SupportBatch2.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨708, .support (SupportBatch2.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨709, .support (SupportBatch2.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨710, .support (SupportBatch2.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨711, .support (SupportBatch2.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨712, .support (SupportBatch2.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨713, .support (SupportBatch2.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨714, .support (SupportBatch2.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨715, .support (SupportBatch2.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨716, .support (SupportBatch2.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block8.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block8.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes8
