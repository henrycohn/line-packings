module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block102
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch24

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes102
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6747, .support (SupportBatch24.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok12 (by rfl) (by rfl))⟩,
  ⟨6750, .support (SupportBatch24.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok12 (by rfl) (by rfl))⟩,
  ⟨6751, .support (SupportBatch24.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok13 (by rfl) (by rfl))⟩,
  ⟨6752, .support (SupportBatch24.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok13 (by rfl) (by rfl))⟩,
  ⟨6753, .support (SupportBatch24.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok13 (by rfl) (by rfl))⟩,
  ⟨6754, .support (SupportBatch24.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok13 (by rfl) (by rfl))⟩,
  ⟨6755, .support (SupportBatch24.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok14 (by rfl) (by rfl))⟩,
  ⟨6756, .support (SupportBatch24.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok14 (by rfl) (by rfl))⟩,
  ⟨6757, .support (SupportBatch24.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok14 (by rfl) (by rfl))⟩,
  ⟨6760, .support (SupportBatch24.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok14 (by rfl) (by rfl))⟩,
  ⟨6761, .support (SupportBatch24.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok15 (by rfl) (by rfl))⟩,
  ⟨6762, .support (SupportBatch24.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok15 (by rfl) (by rfl))⟩,
  ⟨6763, .support (SupportBatch24.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok15 (by rfl) (by rfl))⟩,
  ⟨6766, .support (SupportBatch24.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok15 (by rfl) (by rfl))⟩,
  ⟨6767, .support (SupportBatch24.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok16 (by rfl) (by rfl))⟩,
  ⟨6768, .support (SupportBatch24.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok16 (by rfl) (by rfl))⟩,
  ⟨6769, .positive (stress1Chunk_sound StressBatch1.ok11 6769 (by decide))⟩,
  ⟨6770, .support (SupportBatch24.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok16 (by rfl) (by rfl))⟩,
  ⟨6771, .positive (stress1Chunk_sound StressBatch1.ok11 6771 (by decide))⟩,
  ⟨6772, .support (SupportBatch24.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok16 (by rfl) (by rfl))⟩,
  ⟨6774, .positive (stress1Chunk_sound StressBatch1.ok11 6774 (by decide))⟩,
  ⟨6778, .support (SupportBatch24.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok17 (by rfl) (by rfl))⟩,
  ⟨6780, .positive (stress1Chunk_sound StressBatch1.ok11 6780 (by decide))⟩,
  ⟨6781, .support (SupportBatch24.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok17 (by rfl) (by rfl))⟩,
  ⟨6782, .support (SupportBatch24.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok17 (by rfl) (by rfl))⟩,
  ⟨6784, .support (SupportBatch24.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok17 (by rfl) (by rfl))⟩,
  ⟨6788, .support (SupportBatch24.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok18 (by rfl) (by rfl))⟩,
  ⟨6792, .positive (stress1Chunk_sound StressBatch1.ok11 6792 (by decide))⟩,
  ⟨6794, .support (SupportBatch24.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok18 (by rfl) (by rfl))⟩,
  ⟨6796, .support (SupportBatch24.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok19 (by rfl) (by rfl))⟩,
  ⟨6797, .support (SupportBatch24.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok19 (by rfl) (by rfl))⟩,
  ⟨6798, .support (SupportBatch24.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok19 (by rfl) (by rfl))⟩,
  ⟨6799, .support (SupportBatch24.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok19 (by rfl) (by rfl))⟩,
  ⟨6800, .support (SupportBatch24.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok20 (by rfl) (by rfl))⟩,
  ⟨6802, .support (SupportBatch24.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok20 (by rfl) (by rfl))⟩,
  ⟨6803, .support (SupportBatch24.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok20 (by rfl) (by rfl))⟩,
  ⟨6805, .support (SupportBatch24.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok20 (by rfl) (by rfl))⟩,
  ⟨6806, .support (SupportBatch24.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok21 (by rfl) (by rfl))⟩,
  ⟨6807, .support (SupportBatch24.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok21 (by rfl) (by rfl))⟩,
  ⟨6808, .support (SupportBatch24.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok21 (by rfl) (by rfl))⟩,
  ⟨6810, .support (SupportBatch24.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok21 (by rfl) (by rfl))⟩,
  ⟨6811, .support (SupportBatch24.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok22 (by rfl) (by rfl))⟩,
  ⟨6816, .support (SupportBatch24.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok22 (by rfl) (by rfl))⟩,
  ⟨6821, .positive (stress1Chunk_sound StressBatch1.ok11 6821 (by decide))⟩,
  ⟨6822, .positive (stress1Chunk_sound StressBatch1.ok11 6822 (by decide))⟩,
  ⟨6823, .support (SupportBatch24.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok22 (by rfl) (by rfl))⟩,
  ⟨6824, .support (SupportBatch24.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok22 (by rfl) (by rfl))⟩,
  ⟨6825, .support (SupportBatch24.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block102.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block102.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes102
