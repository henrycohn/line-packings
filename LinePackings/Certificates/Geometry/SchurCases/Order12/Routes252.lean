module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block252
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes252
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14666, .support (SupportBatch53.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok11 (by rfl) (by rfl))⟩,
  ⟨14668, .support (SupportBatch53.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok11 (by rfl) (by rfl))⟩,
  ⟨14670, .support (SupportBatch53.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok11 (by rfl) (by rfl))⟩,
  ⟨14673, .support (SupportBatch53.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok12 (by rfl) (by rfl))⟩,
  ⟨14674, .support (SupportBatch53.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok12 (by rfl) (by rfl))⟩,
  ⟨14676, .support (SupportBatch53.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok13 (by rfl) (by rfl))⟩,
  ⟨14681, .support (SupportBatch53.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok14 (by rfl) (by rfl))⟩,
  ⟨14683, .support (SupportBatch53.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok14 (by rfl) (by rfl))⟩,
  ⟨14684, .support (SupportBatch53.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok14 (by rfl) (by rfl))⟩,
  ⟨14685, .support (SupportBatch53.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok15 (by rfl) (by rfl))⟩,
  ⟨14686, .support (SupportBatch53.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok15 (by rfl) (by rfl))⟩,
  ⟨14687, .support (SupportBatch53.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok15 (by rfl) (by rfl))⟩,
  ⟨14688, .support (SupportBatch53.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok15 (by rfl) (by rfl))⟩,
  ⟨14689, .support (SupportBatch53.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok16 (by rfl) (by rfl))⟩,
  ⟨14690, .support (SupportBatch53.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok16 (by rfl) (by rfl))⟩,
  ⟨14691, .support (SupportBatch53.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok16 (by rfl) (by rfl))⟩,
  ⟨14692, .support (SupportBatch53.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok16 (by rfl) (by rfl))⟩,
  ⟨14694, .positive (stress1Chunk_sound StressBatch2.ok12 14694 (by decide))⟩,
  ⟨14697, .support (SupportBatch53.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok17 (by rfl) (by rfl))⟩,
  ⟨14701, .support (SupportBatch53.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok17 (by rfl) (by rfl))⟩,
  ⟨14703, .support (SupportBatch53.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok17 (by rfl) (by rfl))⟩,
  ⟨14704, .support (SupportBatch53.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok18 (by rfl) (by rfl))⟩,
  ⟨14705, .support (SupportBatch53.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok18 (by rfl) (by rfl))⟩,
  ⟨14707, .support (SupportBatch53.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok18 (by rfl) (by rfl))⟩,
  ⟨14711, .support (SupportBatch53.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok18 (by rfl) (by rfl))⟩,
  ⟨14713, .support (SupportBatch53.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok19 (by rfl) (by rfl))⟩,
  ⟨14716, .support (SupportBatch53.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok19 (by rfl) (by rfl))⟩,
  ⟨14717, .support (SupportBatch53.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok19 (by rfl) (by rfl))⟩,
  ⟨14718, .support (SupportBatch53.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok19 (by rfl) (by rfl))⟩,
  ⟨14721, .support (SupportBatch53.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok20 (by rfl) (by rfl))⟩,
  ⟨14722, .support (SupportBatch53.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok20 (by rfl) (by rfl))⟩,
  ⟨14723, .support (SupportBatch53.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok20 (by rfl) (by rfl))⟩,
  ⟨14724, .support (SupportBatch53.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok21 (by rfl) (by rfl))⟩,
  ⟨14725, .support (SupportBatch53.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok21 (by rfl) (by rfl))⟩,
  ⟨14726, .support (SupportBatch53.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok21 (by rfl) (by rfl))⟩,
  ⟨14727, .support (SupportBatch53.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok21 (by rfl) (by rfl))⟩,
  ⟨14728, .support (SupportBatch53.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok22 (by rfl) (by rfl))⟩,
  ⟨14729, .support (SupportBatch53.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok22 (by rfl) (by rfl))⟩,
  ⟨14731, .support (SupportBatch53.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok22 (by rfl) (by rfl))⟩,
  ⟨14732, .support (SupportBatch53.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok22 (by rfl) (by rfl))⟩,
  ⟨14733, .support (SupportBatch53.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok23 (by rfl) (by rfl))⟩,
  ⟨14734, .support (SupportBatch53.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok23 (by rfl) (by rfl))⟩,
  ⟨14735, .support (SupportBatch53.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok23 (by rfl) (by rfl))⟩,
  ⟨14736, .support (SupportBatch53.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok23 (by rfl) (by rfl))⟩,
  ⟨14737, .support (SupportBatch53.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok24 (by rfl) (by rfl))⟩,
  ⟨14739, .support (SupportBatch53.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block252.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block252.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes252
