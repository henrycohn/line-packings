module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block65
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch15
public import LinePackings.Certificates.Cases.Order12.SupportBatch16

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes65
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4597, .support (SupportBatch15.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok40 (by rfl) (by rfl))⟩,
  ⟨4598, .support (SupportBatch15.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok41 (by rfl) (by rfl))⟩,
  ⟨4600, .support (SupportBatch15.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok41 (by rfl) (by rfl))⟩,
  ⟨4602, .support (SupportBatch15.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok41 (by rfl) (by rfl))⟩,
  ⟨4603, .support (SupportBatch15.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok41 (by rfl) (by rfl))⟩,
  ⟨4604, .support (SupportBatch15.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok42 (by rfl) (by rfl))⟩,
  ⟨4605, .support (SupportBatch15.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok42 (by rfl) (by rfl))⟩,
  ⟨4607, .support (SupportBatch15.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok42 (by rfl) (by rfl))⟩,
  ⟨4608, .support (SupportBatch15.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok42 (by rfl) (by rfl))⟩,
  ⟨4609, .support (SupportBatch15.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok43 (by rfl) (by rfl))⟩,
  ⟨4610, .support (SupportBatch15.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok43 (by rfl) (by rfl))⟩,
  ⟨4611, .positive (stress1Chunk_sound StressBatch1.ok2 4611 (by decide))⟩,
  ⟨4612, .support (SupportBatch15.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok43 (by rfl) (by rfl))⟩,
  ⟨4613, .support (SupportBatch15.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok43 (by rfl) (by rfl))⟩,
  ⟨4614, .support (SupportBatch15.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok44 (by rfl) (by rfl))⟩,
  ⟨4615, .support (SupportBatch15.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok44 (by rfl) (by rfl))⟩,
  ⟨4616, .support (SupportBatch15.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok44 (by rfl) (by rfl))⟩,
  ⟨4617, .support (SupportBatch15.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok44 (by rfl) (by rfl))⟩,
  ⟨4618, .support (SupportBatch15.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok45 (by rfl) (by rfl))⟩,
  ⟨4619, .support (SupportBatch15.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok45 (by rfl) (by rfl))⟩,
  ⟨4620, .support (SupportBatch15.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok45 (by rfl) (by rfl))⟩,
  ⟨4621, .support (SupportBatch15.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok45 (by rfl) (by rfl))⟩,
  ⟨4622, .support (SupportBatch15.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok46 (by rfl) (by rfl))⟩,
  ⟨4623, .support (SupportBatch15.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok46 (by rfl) (by rfl))⟩,
  ⟨4624, .support (SupportBatch15.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok46 (by rfl) (by rfl))⟩,
  ⟨4625, .support (SupportBatch15.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok46 (by rfl) (by rfl))⟩,
  ⟨4626, .support (SupportBatch15.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok47 (by rfl) (by rfl))⟩,
  ⟨4627, .support (SupportBatch15.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok47 (by rfl) (by rfl))⟩,
  ⟨4628, .support (SupportBatch15.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok47 (by rfl) (by rfl))⟩,
  ⟨4629, .support (SupportBatch15.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok47 (by rfl) (by rfl))⟩,
  ⟨4630, .support (SupportBatch15.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok48 (by rfl) (by rfl))⟩,
  ⟨4631, .support (SupportBatch15.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok48 (by rfl) (by rfl))⟩,
  ⟨4632, .support (SupportBatch15.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok48 (by rfl) (by rfl))⟩,
  ⟨4633, .support (SupportBatch15.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok48 (by rfl) (by rfl))⟩,
  ⟨4634, .support (SupportBatch15.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok49 (by rfl) (by rfl))⟩,
  ⟨4635, .support (SupportBatch15.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok49 (by rfl) (by rfl))⟩,
  ⟨4636, .support (SupportBatch15.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok49 (by rfl) (by rfl))⟩,
  ⟨4637, .support (SupportBatch15.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok49 (by rfl) (by rfl))⟩,
  ⟨4638, .support (SupportBatch16.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok0 (by rfl) (by rfl))⟩,
  ⟨4639, .support (SupportBatch16.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok0 (by rfl) (by rfl))⟩,
  ⟨4640, .support (SupportBatch16.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok0 (by rfl) (by rfl))⟩,
  ⟨4641, .support (SupportBatch16.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok0 (by rfl) (by rfl))⟩,
  ⟨4642, .support (SupportBatch16.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok1 (by rfl) (by rfl))⟩,
  ⟨4643, .support (SupportBatch16.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok1 (by rfl) (by rfl))⟩,
  ⟨4644, .support (SupportBatch16.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok1 (by rfl) (by rfl))⟩,
  ⟨4645, .support (SupportBatch16.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok1 (by rfl) (by rfl))⟩,
  ⟨4646, .support (SupportBatch16.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok2 (by rfl) (by rfl))⟩,
  ⟨4648, .support (SupportBatch16.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok2 (by rfl) (by rfl))⟩,
  ⟨4649, .support (SupportBatch16.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok2 (by rfl) (by rfl))⟩,
  ⟨4650, .support (SupportBatch16.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok2 (by rfl) (by rfl))⟩,
  ⟨4651, .support (SupportBatch16.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok3 (by rfl) (by rfl))⟩,
  ⟨4652, .support (SupportBatch16.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok3 (by rfl) (by rfl))⟩,
  ⟨4653, .positive (stress1Chunk_sound StressBatch1.ok2 4653 (by decide))⟩,
  ⟨4654, .positive (stress1Chunk_sound StressBatch1.ok3 4654 (by decide))⟩,
  ⟨4655, .support (SupportBatch16.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok3 (by rfl) (by rfl))⟩,
  ⟨4656, .support (SupportBatch16.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok3 (by rfl) (by rfl))⟩,
  ⟨4657, .support (SupportBatch16.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block65.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block65.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes65
