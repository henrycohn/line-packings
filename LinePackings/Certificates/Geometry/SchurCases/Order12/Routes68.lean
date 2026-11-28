module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block68
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch16

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes68
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4765, .support (SupportBatch16.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok26 (by rfl) (by rfl))⟩,
  ⟨4766, .positive (stress1Chunk_sound StressBatch1.ok3 4766 (by decide))⟩,
  ⟨4767, .support (SupportBatch16.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok26 (by rfl) (by rfl))⟩,
  ⟨4768, .positive (stress1Chunk_sound StressBatch1.ok3 4768 (by decide))⟩,
  ⟨4769, .support (SupportBatch16.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok26 (by rfl) (by rfl))⟩,
  ⟨4770, .support (SupportBatch16.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok26 (by rfl) (by rfl))⟩,
  ⟨4771, .support (SupportBatch16.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok27 (by rfl) (by rfl))⟩,
  ⟨4772, .support (SupportBatch16.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok27 (by rfl) (by rfl))⟩,
  ⟨4773, .positive (stress1Chunk_sound StressBatch1.ok3 4773 (by decide))⟩,
  ⟨4774, .positive (stress1Chunk_sound StressBatch1.ok3 4774 (by decide))⟩,
  ⟨4775, .support (SupportBatch16.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok27 (by rfl) (by rfl))⟩,
  ⟨4777, .support (SupportBatch16.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok28 (by rfl) (by rfl))⟩,
  ⟨4778, .support (SupportBatch16.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok28 (by rfl) (by rfl))⟩,
  ⟨4779, .support (SupportBatch16.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok28 (by rfl) (by rfl))⟩,
  ⟨4780, .support (SupportBatch16.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok28 (by rfl) (by rfl))⟩,
  ⟨4782, .support (SupportBatch16.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok29 (by rfl) (by rfl))⟩,
  ⟨4783, .support (SupportBatch16.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok29 (by rfl) (by rfl))⟩,
  ⟨4784, .support (SupportBatch16.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok29 (by rfl) (by rfl))⟩,
  ⟨4786, .support (SupportBatch16.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok29 (by rfl) (by rfl))⟩,
  ⟨4787, .support (SupportBatch16.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok30 (by rfl) (by rfl))⟩,
  ⟨4788, .support (SupportBatch16.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok30 (by rfl) (by rfl))⟩,
  ⟨4789, .support (SupportBatch16.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok30 (by rfl) (by rfl))⟩,
  ⟨4790, .support (SupportBatch16.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok30 (by rfl) (by rfl))⟩,
  ⟨4791, .support (SupportBatch16.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok31 (by rfl) (by rfl))⟩,
  ⟨4792, .support (SupportBatch16.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok31 (by rfl) (by rfl))⟩,
  ⟨4793, .support (SupportBatch16.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok31 (by rfl) (by rfl))⟩,
  ⟨4794, .support (SupportBatch16.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok31 (by rfl) (by rfl))⟩,
  ⟨4795, .positive (stress1Chunk_sound StressBatch1.ok3 4795 (by decide))⟩,
  ⟨4796, .support (SupportBatch16.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok32 (by rfl) (by rfl))⟩,
  ⟨4797, .support (SupportBatch16.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok32 (by rfl) (by rfl))⟩,
  ⟨4798, .support (SupportBatch16.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok32 (by rfl) (by rfl))⟩,
  ⟨4799, .support (SupportBatch16.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok32 (by rfl) (by rfl))⟩,
  ⟨4800, .support (SupportBatch16.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok33 (by rfl) (by rfl))⟩,
  ⟨4801, .support (SupportBatch16.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok33 (by rfl) (by rfl))⟩,
  ⟨4802, .support (SupportBatch16.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok33 (by rfl) (by rfl))⟩,
  ⟨4804, .support (SupportBatch16.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok33 (by rfl) (by rfl))⟩,
  ⟨4805, .support (SupportBatch16.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok34 (by rfl) (by rfl))⟩,
  ⟨4806, .support (SupportBatch16.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok34 (by rfl) (by rfl))⟩,
  ⟨4807, .support (SupportBatch16.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok34 (by rfl) (by rfl))⟩,
  ⟨4808, .support (SupportBatch16.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok34 (by rfl) (by rfl))⟩,
  ⟨4809, .support (SupportBatch16.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok35 (by rfl) (by rfl))⟩,
  ⟨4810, .support (SupportBatch16.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok35 (by rfl) (by rfl))⟩,
  ⟨4811, .support (SupportBatch16.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok35 (by rfl) (by rfl))⟩,
  ⟨4813, .support (SupportBatch16.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok35 (by rfl) (by rfl))⟩,
  ⟨4814, .support (SupportBatch16.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok36 (by rfl) (by rfl))⟩,
  ⟨4815, .support (SupportBatch16.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block68.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block68.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes68
