module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block63
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch15

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes63
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4503, .support (SupportBatch15.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok21 (by rfl) (by rfl))⟩,
  ⟨4504, .support (SupportBatch15.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok21 (by rfl) (by rfl))⟩,
  ⟨4505, .support (SupportBatch15.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok21 (by rfl) (by rfl))⟩,
  ⟨4506, .support (SupportBatch15.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok21 (by rfl) (by rfl))⟩,
  ⟨4507, .support (SupportBatch15.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok22 (by rfl) (by rfl))⟩,
  ⟨4508, .positive (stress1Chunk_sound StressBatch1.ok2 4508 (by decide))⟩,
  ⟨4509, .support (SupportBatch15.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok22 (by rfl) (by rfl))⟩,
  ⟨4510, .support (SupportBatch15.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok22 (by rfl) (by rfl))⟩,
  ⟨4511, .support (SupportBatch15.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok22 (by rfl) (by rfl))⟩,
  ⟨4513, .support (SupportBatch15.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok23 (by rfl) (by rfl))⟩,
  ⟨4514, .support (SupportBatch15.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok23 (by rfl) (by rfl))⟩,
  ⟨4515, .support (SupportBatch15.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok23 (by rfl) (by rfl))⟩,
  ⟨4516, .support (SupportBatch15.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok23 (by rfl) (by rfl))⟩,
  ⟨4517, .support (SupportBatch15.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok24 (by rfl) (by rfl))⟩,
  ⟨4518, .positive (stress1Chunk_sound StressBatch1.ok2 4518 (by decide))⟩,
  ⟨4519, .support (SupportBatch15.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok24 (by rfl) (by rfl))⟩,
  ⟨4520, .support (SupportBatch15.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok24 (by rfl) (by rfl))⟩,
  ⟨4521, .positive (stress1Chunk_sound StressBatch1.ok2 4521 (by decide))⟩,
  ⟨4522, .support (SupportBatch15.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok24 (by rfl) (by rfl))⟩,
  ⟨4523, .support (SupportBatch15.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok25 (by rfl) (by rfl))⟩,
  ⟨4524, .support (SupportBatch15.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok25 (by rfl) (by rfl))⟩,
  ⟨4525, .support (SupportBatch15.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok25 (by rfl) (by rfl))⟩,
  ⟨4526, .support (SupportBatch15.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok25 (by rfl) (by rfl))⟩,
  ⟨4527, .support (SupportBatch15.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok26 (by rfl) (by rfl))⟩,
  ⟨4528, .support (SupportBatch15.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok26 (by rfl) (by rfl))⟩,
  ⟨4529, .support (SupportBatch15.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok26 (by rfl) (by rfl))⟩,
  ⟨4530, .support (SupportBatch15.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok26 (by rfl) (by rfl))⟩,
  ⟨4531, .support (SupportBatch15.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok27 (by rfl) (by rfl))⟩,
  ⟨4532, .support (SupportBatch15.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok27 (by rfl) (by rfl))⟩,
  ⟨4533, .support (SupportBatch15.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok27 (by rfl) (by rfl))⟩,
  ⟨4534, .positive (stress1Chunk_sound StressBatch1.ok2 4534 (by decide))⟩,
  ⟨4535, .support (SupportBatch15.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok27 (by rfl) (by rfl))⟩,
  ⟨4536, .support (SupportBatch15.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok28 (by rfl) (by rfl))⟩,
  ⟨4537, .support (SupportBatch15.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok28 (by rfl) (by rfl))⟩,
  ⟨4538, .support (SupportBatch15.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok28 (by rfl) (by rfl))⟩,
  ⟨4540, .support (SupportBatch15.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok28 (by rfl) (by rfl))⟩,
  ⟨4541, .support (SupportBatch15.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok29 (by rfl) (by rfl))⟩,
  ⟨4542, .support (SupportBatch15.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok29 (by rfl) (by rfl))⟩,
  ⟨4543, .support (SupportBatch15.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok29 (by rfl) (by rfl))⟩,
  ⟨4544, .support (SupportBatch15.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok29 (by rfl) (by rfl))⟩,
  ⟨4545, .support (SupportBatch15.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok30 (by rfl) (by rfl))⟩,
  ⟨4546, .positive (stress1Chunk_sound StressBatch1.ok2 4546 (by decide))⟩,
  ⟨4547, .support (SupportBatch15.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok30 (by rfl) (by rfl))⟩,
  ⟨4548, .support (SupportBatch15.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok30 (by rfl) (by rfl))⟩,
  ⟨4549, .support (SupportBatch15.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok30 (by rfl) (by rfl))⟩,
  ⟨4550, .support (SupportBatch15.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok31 (by rfl) (by rfl))⟩,
  ⟨4551, .support (SupportBatch15.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok31 (by rfl) (by rfl))⟩,
  ⟨4552, .support (SupportBatch15.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok31 (by rfl) (by rfl))⟩,
  ⟨4553, .support (SupportBatch15.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok31 (by rfl) (by rfl))⟩,
  ⟨4554, .support (SupportBatch15.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok32 (by rfl) (by rfl))⟩,
  ⟨4555, .support (SupportBatch15.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok32 (by rfl) (by rfl))⟩,
  ⟨4556, .support (SupportBatch15.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block63.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block63.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes63
