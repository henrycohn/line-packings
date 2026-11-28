module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block29
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes29
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4594, .support (SupportBatch10.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨4596, .support (SupportBatch10.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨4598, .support (SupportBatch10.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨4599, .support (SupportBatch10.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨4601, .support (SupportBatch10.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨4602, .support (SupportBatch10.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨4606, .support (SupportBatch10.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨4612, .positive (stress1Chunk_sound StressBatch1.ok1 4612 (by decide))⟩,
  ⟨4613, .support (SupportBatch10.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨4615, .support (SupportBatch10.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨4618, .support (SupportBatch10.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨4620, .support (SupportBatch10.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨4622, .support (SupportBatch10.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨4623, .support (SupportBatch10.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨4625, .support (SupportBatch10.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨4627, .support (SupportBatch10.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨4630, .support (SupportBatch10.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨4642, .support (SupportBatch10.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨4646, .support (SupportBatch10.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨4647, .support (SupportBatch10.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨4649, .support (SupportBatch10.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨4651, .support (SupportBatch10.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨4656, .support (SupportBatch10.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨4664, .support (SupportBatch10.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨4665, .support (SupportBatch10.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨4666, .support (SupportBatch10.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨4668, .support (SupportBatch10.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨4677, .positive (stress1Chunk_sound StressBatch1.ok1 4677 (by decide))⟩,
  ⟨4678, .support (SupportBatch10.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨4679, .positive (stress1Chunk_sound StressBatch1.ok1 4679 (by decide))⟩,
  ⟨4680, .support (SupportBatch10.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨4681, .support (SupportBatch10.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨4682, .support (SupportBatch10.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨4683, .positive (stress1Chunk_sound StressBatch1.ok1 4683 (by decide))⟩,
  ⟨4684, .support (SupportBatch10.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨4687, .positive (stress1Chunk_sound StressBatch1.ok2 4687 (by decide))⟩,
  ⟨4688, .support (SupportBatch10.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨4689, .support (SupportBatch10.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨4690, .positive (stress1Chunk_sound StressBatch1.ok2 4690 (by decide))⟩,
  ⟨4693, .support (SupportBatch10.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨4694, .positive (stress1Chunk_sound StressBatch1.ok2 4694 (by decide))⟩,
  ⟨4699, .support (SupportBatch10.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨4700, .support (SupportBatch10.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨4703, .support (SupportBatch10.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨4705, .support (SupportBatch10.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨4707, .support (SupportBatch10.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨4708, .support (SupportBatch10.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨4715, .support (SupportBatch10.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨4716, .support (SupportBatch10.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨4719, .support (SupportBatch10.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨4729, .support (SupportBatch10.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok41 (by rfl) (by rfl))⟩,
  ⟨4730, .positive (stress1Chunk_sound StressBatch1.ok2 4730 (by decide))⟩,
  ⟨4731, .support (SupportBatch10.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok41 (by rfl) (by rfl))⟩,
  ⟨4732, .support (SupportBatch10.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok41 (by rfl) (by rfl))⟩,
  ⟨4733, .positive (stress1Chunk_sound StressBatch1.ok2 4733 (by decide))⟩,
  ⟨4734, .support (SupportBatch10.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨4735, .support (SupportBatch10.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨4736, .support (SupportBatch10.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨4739, .support (SupportBatch10.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨4741, .support (SupportBatch10.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨4743, .support (SupportBatch10.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨4744, .support (SupportBatch10.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨4745, .support (SupportBatch10.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨4746, .support (SupportBatch10.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨4747, .support (SupportBatch10.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨4748, .support (SupportBatch10.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨4749, .positive (stress1Chunk_sound StressBatch1.ok2 4749 (by decide))⟩,
  ⟨4750, .support (SupportBatch10.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨4756, .positive (stress1Chunk_sound StressBatch1.ok2 4756 (by decide))⟩,
  ⟨4757, .support (SupportBatch10.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨4758, .support (SupportBatch10.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨4759, .positive (stress1Chunk_sound StressBatch1.ok2 4759 (by decide))⟩,
  ⟨4760, .support (SupportBatch10.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨4761, .support (SupportBatch10.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨4762, .support (SupportBatch10.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨4765, .support (SupportBatch10.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨4767, .support (SupportBatch10.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨4768, .support (SupportBatch10.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨4769, .positive (stress1Chunk_sound StressBatch1.ok2 4769 (by decide))⟩,
  ⟨4770, .support (SupportBatch10.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨4771, .positive (stress1Chunk_sound StressBatch1.ok2 4771 (by decide))⟩,
  ⟨4772, .support (SupportBatch10.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨4773, .positive (stress1Chunk_sound StressBatch1.ok2 4773 (by decide))⟩,
  ⟨4774, .support (SupportBatch10.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨4776, .support (SupportBatch10.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨4797, .support (SupportBatch10.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block29.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block29.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes29
