module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block115
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch27

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes115
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7729, .support (SupportBatch27.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok23 (by rfl) (by rfl))⟩,
  ⟨7730, .support (SupportBatch27.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok24 (by rfl) (by rfl))⟩,
  ⟨7731, .support (SupportBatch27.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok24 (by rfl) (by rfl))⟩,
  ⟨7732, .support (SupportBatch27.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok24 (by rfl) (by rfl))⟩,
  ⟨7733, .support (SupportBatch27.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok24 (by rfl) (by rfl))⟩,
  ⟨7735, .support (SupportBatch27.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok25 (by rfl) (by rfl))⟩,
  ⟨7736, .support (SupportBatch27.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok25 (by rfl) (by rfl))⟩,
  ⟨7737, .support (SupportBatch27.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok25 (by rfl) (by rfl))⟩,
  ⟨7738, .support (SupportBatch27.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok25 (by rfl) (by rfl))⟩,
  ⟨7739, .support (SupportBatch27.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok26 (by rfl) (by rfl))⟩,
  ⟨7741, .support (SupportBatch27.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok26 (by rfl) (by rfl))⟩,
  ⟨7743, .support (SupportBatch27.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok26 (by rfl) (by rfl))⟩,
  ⟨7746, .support (SupportBatch27.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok26 (by rfl) (by rfl))⟩,
  ⟨7747, .support (SupportBatch27.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok27 (by rfl) (by rfl))⟩,
  ⟨7751, .support (SupportBatch27.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok27 (by rfl) (by rfl))⟩,
  ⟨7759, .support (SupportBatch27.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok29 (by rfl) (by rfl))⟩,
  ⟨7760, .support (SupportBatch27.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok29 (by rfl) (by rfl))⟩,
  ⟨7762, .support (SupportBatch27.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok29 (by rfl) (by rfl))⟩,
  ⟨7764, .support (SupportBatch27.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok30 (by rfl) (by rfl))⟩,
  ⟨7769, .positive (stress1Chunk_sound StressBatch1.ok13 7769 (by decide))⟩,
  ⟨7770, .support (SupportBatch27.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok30 (by rfl) (by rfl))⟩,
  ⟨7771, .support (SupportBatch27.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok30 (by rfl) (by rfl))⟩,
  ⟨7780, .positive (stress1Chunk_sound StressBatch1.ok13 7780 (by decide))⟩,
  ⟨7781, .support (SupportBatch27.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok30 (by rfl) (by rfl))⟩,
  ⟨7782, .support (SupportBatch27.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok31 (by rfl) (by rfl))⟩,
  ⟨7783, .positive (stress1Chunk_sound StressBatch1.ok13 7783 (by decide))⟩,
  ⟨7784, .support (SupportBatch27.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok31 (by rfl) (by rfl))⟩,
  ⟨7785, .support (SupportBatch27.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok31 (by rfl) (by rfl))⟩,
  ⟨7786, .support (SupportBatch27.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok31 (by rfl) (by rfl))⟩,
  ⟨7787, .support (SupportBatch27.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok32 (by rfl) (by rfl))⟩,
  ⟨7788, .support (SupportBatch27.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok32 (by rfl) (by rfl))⟩,
  ⟨7789, .support (SupportBatch27.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok32 (by rfl) (by rfl))⟩,
  ⟨7790, .support (SupportBatch27.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok32 (by rfl) (by rfl))⟩,
  ⟨7791, .support (SupportBatch27.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok33 (by rfl) (by rfl))⟩,
  ⟨7792, .support (SupportBatch27.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok33 (by rfl) (by rfl))⟩,
  ⟨7793, .support (SupportBatch27.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok33 (by rfl) (by rfl))⟩,
  ⟨7794, .support (SupportBatch27.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok33 (by rfl) (by rfl))⟩,
  ⟨7795, .support (SupportBatch27.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok34 (by rfl) (by rfl))⟩,
  ⟨7796, .support (SupportBatch27.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok34 (by rfl) (by rfl))⟩,
  ⟨7802, .support (SupportBatch27.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok34 (by rfl) (by rfl))⟩,
  ⟨7804, .positive (stress1Chunk_sound StressBatch1.ok13 7804 (by decide))⟩,
  ⟨7805, .support (SupportBatch27.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok34 (by rfl) (by rfl))⟩,
  ⟨7806, .support (SupportBatch27.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok35 (by rfl) (by rfl))⟩,
  ⟨7807, .support (SupportBatch27.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok35 (by rfl) (by rfl))⟩,
  ⟨7808, .support (SupportBatch27.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok35 (by rfl) (by rfl))⟩,
  ⟨7809, .support (SupportBatch27.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok35 (by rfl) (by rfl))⟩,
  ⟨7811, .positive (stress1Chunk_sound StressBatch1.ok13 7811 (by decide))⟩,
  ⟨7812, .support (SupportBatch27.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok36 (by rfl) (by rfl))⟩,
  ⟨7813, .positive (stress1Chunk_sound StressBatch1.ok13 7813 (by decide))⟩,
  ⟨7814, .support (SupportBatch27.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok36 (by rfl) (by rfl))⟩,
  ⟨7815, .positive (stress1Chunk_sound StressBatch1.ok14 7815 (by decide))⟩,
  ⟨7816, .support (SupportBatch27.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok36 (by rfl) (by rfl))⟩,
  ⟨7817, .support (SupportBatch27.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok36 (by rfl) (by rfl))⟩,
  ⟨7818, .support (SupportBatch27.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok37 (by rfl) (by rfl))⟩,
  ⟨7819, .positive (stress1Chunk_sound StressBatch1.ok14 7819 (by decide))⟩,
  ⟨7820, .support (SupportBatch27.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok37 (by rfl) (by rfl))⟩,
  ⟨7821, .support (SupportBatch27.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok37 (by rfl) (by rfl))⟩,
  ⟨7822, .positive (stress1Chunk_sound StressBatch1.ok14 7822 (by decide))⟩,
  ⟨7823, .support (SupportBatch27.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok37 (by rfl) (by rfl))⟩,
  ⟨7824, .support (SupportBatch27.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok38 (by rfl) (by rfl))⟩,
  ⟨7825, .support (SupportBatch27.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok38 (by rfl) (by rfl))⟩,
  ⟨7826, .support (SupportBatch27.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok38 (by rfl) (by rfl))⟩,
  ⟨7828, .support (SupportBatch27.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block115.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block115.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes115
