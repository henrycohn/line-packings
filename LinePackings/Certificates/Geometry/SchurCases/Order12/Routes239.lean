module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block239
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes239
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13553, .support (SupportBatch50.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok14 (by rfl) (by rfl))⟩,
  ⟨13555, .support (SupportBatch50.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok14 (by rfl) (by rfl))⟩,
  ⟨13556, .support (SupportBatch50.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok14 (by rfl) (by rfl))⟩,
  ⟨13557, .support (SupportBatch50.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok15 (by rfl) (by rfl))⟩,
  ⟨13558, .support (SupportBatch50.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok15 (by rfl) (by rfl))⟩,
  ⟨13559, .support (SupportBatch50.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok15 (by rfl) (by rfl))⟩,
  ⟨13560, .support (SupportBatch50.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok15 (by rfl) (by rfl))⟩,
  ⟨13561, .support (SupportBatch50.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok16 (by rfl) (by rfl))⟩,
  ⟨13562, .support (SupportBatch50.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok16 (by rfl) (by rfl))⟩,
  ⟨13563, .support (SupportBatch50.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok16 (by rfl) (by rfl))⟩,
  ⟨13565, .support (SupportBatch50.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok16 (by rfl) (by rfl))⟩,
  ⟨13566, .support (SupportBatch50.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok17 (by rfl) (by rfl))⟩,
  ⟨13567, .support (SupportBatch50.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok17 (by rfl) (by rfl))⟩,
  ⟨13568, .support (SupportBatch50.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok17 (by rfl) (by rfl))⟩,
  ⟨13570, .support (SupportBatch50.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok17 (by rfl) (by rfl))⟩,
  ⟨13571, .support (SupportBatch50.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok18 (by rfl) (by rfl))⟩,
  ⟨13572, .support (SupportBatch50.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok18 (by rfl) (by rfl))⟩,
  ⟨13574, .support (SupportBatch50.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok18 (by rfl) (by rfl))⟩,
  ⟨13575, .support (SupportBatch50.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok18 (by rfl) (by rfl))⟩,
  ⟨13576, .support (SupportBatch50.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok19 (by rfl) (by rfl))⟩,
  ⟨13577, .support (SupportBatch50.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok19 (by rfl) (by rfl))⟩,
  ⟨13579, .support (SupportBatch50.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok19 (by rfl) (by rfl))⟩,
  ⟨13580, .support (SupportBatch50.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok19 (by rfl) (by rfl))⟩,
  ⟨13585, .support (SupportBatch50.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok20 (by rfl) (by rfl))⟩,
  ⟨13587, .support (SupportBatch50.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok20 (by rfl) (by rfl))⟩,
  ⟨13591, .support (SupportBatch50.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok20 (by rfl) (by rfl))⟩,
  ⟨13592, .support (SupportBatch50.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok20 (by rfl) (by rfl))⟩,
  ⟨13593, .support (SupportBatch50.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok21 (by rfl) (by rfl))⟩,
  ⟨13595, .support (SupportBatch50.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok21 (by rfl) (by rfl))⟩,
  ⟨13596, .positive (stress1Chunk_sound StressBatch2.ok12 13596 (by decide))⟩,
  ⟨13597, .support (SupportBatch50.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok21 (by rfl) (by rfl))⟩,
  ⟨13602, .support (SupportBatch50.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok21 (by rfl) (by rfl))⟩,
  ⟨13607, .support (SupportBatch50.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok22 (by rfl) (by rfl))⟩,
  ⟨13614, .support (SupportBatch50.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok22 (by rfl) (by rfl))⟩,
  ⟨13615, .support (SupportBatch50.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok22 (by rfl) (by rfl))⟩,
  ⟨13616, .support (SupportBatch50.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok22 (by rfl) (by rfl))⟩,
  ⟨13617, .support (SupportBatch50.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok23 (by rfl) (by rfl))⟩,
  ⟨13619, .support (SupportBatch50.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok23 (by rfl) (by rfl))⟩,
  ⟨13621, .support (SupportBatch50.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok23 (by rfl) (by rfl))⟩,
  ⟨13625, .support (SupportBatch50.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok23 (by rfl) (by rfl))⟩,
  ⟨13627, .support (SupportBatch50.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block239.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block239.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes239
