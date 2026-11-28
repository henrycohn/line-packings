module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block69
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch16

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes69
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4816, .support (SupportBatch16.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok36 (by rfl) (by rfl))⟩,
  ⟨4818, .support (SupportBatch16.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok36 (by rfl) (by rfl))⟩,
  ⟨4819, .support (SupportBatch16.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok37 (by rfl) (by rfl))⟩,
  ⟨4821, .support (SupportBatch16.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok37 (by rfl) (by rfl))⟩,
  ⟨4825, .support (SupportBatch16.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok37 (by rfl) (by rfl))⟩,
  ⟨4827, .support (SupportBatch16.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok37 (by rfl) (by rfl))⟩,
  ⟨4828, .support (SupportBatch16.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok38 (by rfl) (by rfl))⟩,
  ⟨4829, .support (SupportBatch16.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok38 (by rfl) (by rfl))⟩,
  ⟨4830, .positive (stress1Chunk_sound StressBatch1.ok3 4830 (by decide))⟩,
  ⟨4831, .positive (stress1Chunk_sound StressBatch1.ok3 4831 (by decide))⟩,
  ⟨4832, .support (SupportBatch16.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok38 (by rfl) (by rfl))⟩,
  ⟨4833, .support (SupportBatch16.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok38 (by rfl) (by rfl))⟩,
  ⟨4834, .support (SupportBatch16.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok39 (by rfl) (by rfl))⟩,
  ⟨4835, .support (SupportBatch16.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok39 (by rfl) (by rfl))⟩,
  ⟨4836, .support (SupportBatch16.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok39 (by rfl) (by rfl))⟩,
  ⟨4837, .support (SupportBatch16.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok39 (by rfl) (by rfl))⟩,
  ⟨4838, .support (SupportBatch16.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok40 (by rfl) (by rfl))⟩,
  ⟨4839, .support (SupportBatch16.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok40 (by rfl) (by rfl))⟩,
  ⟨4840, .support (SupportBatch16.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok40 (by rfl) (by rfl))⟩,
  ⟨4841, .support (SupportBatch16.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok40 (by rfl) (by rfl))⟩,
  ⟨4842, .support (SupportBatch16.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok41 (by rfl) (by rfl))⟩,
  ⟨4843, .support (SupportBatch16.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok41 (by rfl) (by rfl))⟩,
  ⟨4844, .support (SupportBatch16.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok41 (by rfl) (by rfl))⟩,
  ⟨4845, .support (SupportBatch16.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok41 (by rfl) (by rfl))⟩,
  ⟨4846, .support (SupportBatch16.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok42 (by rfl) (by rfl))⟩,
  ⟨4847, .support (SupportBatch16.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok42 (by rfl) (by rfl))⟩,
  ⟨4849, .support (SupportBatch16.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok42 (by rfl) (by rfl))⟩,
  ⟨4850, .support (SupportBatch16.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok42 (by rfl) (by rfl))⟩,
  ⟨4851, .support (SupportBatch16.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok43 (by rfl) (by rfl))⟩,
  ⟨4852, .support (SupportBatch16.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok43 (by rfl) (by rfl))⟩,
  ⟨4853, .support (SupportBatch16.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok43 (by rfl) (by rfl))⟩,
  ⟨4854, .positive (stress1Chunk_sound StressBatch1.ok3 4854 (by decide))⟩,
  ⟨4855, .support (SupportBatch16.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok43 (by rfl) (by rfl))⟩,
  ⟨4856, .support (SupportBatch16.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok44 (by rfl) (by rfl))⟩,
  ⟨4857, .support (SupportBatch16.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok44 (by rfl) (by rfl))⟩,
  ⟨4858, .positive (stress1Chunk_sound StressBatch1.ok3 4858 (by decide))⟩,
  ⟨4859, .support (SupportBatch16.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok44 (by rfl) (by rfl))⟩,
  ⟨4860, .positive (stress1Chunk_sound StressBatch1.ok3 4860 (by decide))⟩,
  ⟨4861, .support (SupportBatch16.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok44 (by rfl) (by rfl))⟩,
  ⟨4862, .support (SupportBatch16.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok45 (by rfl) (by rfl))⟩,
  ⟨4863, .support (SupportBatch16.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok45 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block69.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block69.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes69
