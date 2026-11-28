module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block28
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes28
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4508, .support (SupportBatch10.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨4509, .support (SupportBatch10.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨4510, .support (SupportBatch10.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨4511, .support (SupportBatch10.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨4512, .support (SupportBatch10.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨4513, .support (SupportBatch10.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨4514, .support (SupportBatch10.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨4515, .support (SupportBatch10.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨4516, .support (SupportBatch10.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨4517, .support (SupportBatch10.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨4518, .support (SupportBatch10.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨4521, .support (SupportBatch10.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨4522, .support (SupportBatch10.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨4524, .support (SupportBatch10.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨4525, .support (SupportBatch10.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨4526, .support (SupportBatch10.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨4527, .support (SupportBatch10.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨4528, .support (SupportBatch10.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨4529, .support (SupportBatch10.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨4530, .support (SupportBatch10.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨4531, .support (SupportBatch10.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨4532, .support (SupportBatch10.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨4533, .support (SupportBatch10.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨4534, .support (SupportBatch10.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨4535, .support (SupportBatch10.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨4536, .support (SupportBatch10.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨4539, .support (SupportBatch10.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨4540, .support (SupportBatch10.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨4541, .support (SupportBatch10.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨4542, .support (SupportBatch10.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨4543, .support (SupportBatch10.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨4544, .support (SupportBatch10.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨4545, .support (SupportBatch10.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨4546, .support (SupportBatch10.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨4547, .support (SupportBatch10.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨4548, .support (SupportBatch10.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨4549, .support (SupportBatch10.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨4550, .support (SupportBatch10.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨4551, .support (SupportBatch10.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨4552, .support (SupportBatch10.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨4553, .support (SupportBatch10.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨4554, .support (SupportBatch10.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨4555, .support (SupportBatch10.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨4556, .support (SupportBatch10.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨4557, .support (SupportBatch10.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨4558, .support (SupportBatch10.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨4559, .support (SupportBatch10.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨4560, .support (SupportBatch10.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨4561, .support (SupportBatch10.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨4562, .support (SupportBatch10.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨4563, .support (SupportBatch10.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨4564, .support (SupportBatch10.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨4565, .support (SupportBatch10.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨4566, .support (SupportBatch10.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨4568, .support (SupportBatch10.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨4569, .support (SupportBatch10.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨4571, .support (SupportBatch10.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨4573, .support (SupportBatch10.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨4574, .support (SupportBatch10.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨4575, .support (SupportBatch10.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨4577, .support (SupportBatch10.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨4579, .support (SupportBatch10.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨4581, .support (SupportBatch10.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨4583, .support (SupportBatch10.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨4584, .support (SupportBatch10.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨4585, .positive (stress1Chunk_sound StressBatch1.ok1 4585 (by decide))⟩,
  ⟨4586, .support (SupportBatch10.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨4587, .support (SupportBatch10.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨4589, .support (SupportBatch10.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨4590, .support (SupportBatch10.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨4592, .support (SupportBatch10.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨4593, .support (SupportBatch10.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block28.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block28.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes28
