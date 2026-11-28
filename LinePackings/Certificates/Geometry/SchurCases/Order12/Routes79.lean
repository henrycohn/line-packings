module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block79
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch19

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes79
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5432, .support (SupportBatch19.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok12 (by rfl) (by rfl))⟩,
  ⟨5433, .support (SupportBatch19.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok12 (by rfl) (by rfl))⟩,
  ⟨5434, .support (SupportBatch19.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok13 (by rfl) (by rfl))⟩,
  ⟨5435, .positive (stress1Chunk_sound StressBatch1.ok7 5435 (by decide))⟩,
  ⟨5436, .positive (stress1Chunk_sound StressBatch1.ok7 5436 (by decide))⟩,
  ⟨5437, .positive (stress1Chunk_sound StressBatch1.ok7 5437 (by decide))⟩,
  ⟨5438, .positive (stress1Chunk_sound StressBatch1.ok7 5438 (by decide))⟩,
  ⟨5439, .positive (stress1Chunk_sound StressBatch1.ok7 5439 (by decide))⟩,
  ⟨5440, .support (SupportBatch19.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok13 (by rfl) (by rfl))⟩,
  ⟨5441, .support (SupportBatch19.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok13 (by rfl) (by rfl))⟩,
  ⟨5442, .positive (stress1Chunk_sound StressBatch1.ok8 5442 (by decide))⟩,
  ⟨5443, .positive (stress1Chunk_sound StressBatch1.ok8 5443 (by decide))⟩,
  ⟨5444, .support (SupportBatch19.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok13 (by rfl) (by rfl))⟩,
  ⟨5445, .support (SupportBatch19.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok14 (by rfl) (by rfl))⟩,
  ⟨5446, .support (SupportBatch19.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok14 (by rfl) (by rfl))⟩,
  ⟨5447, .support (SupportBatch19.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok14 (by rfl) (by rfl))⟩,
  ⟨5448, .support (SupportBatch19.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok14 (by rfl) (by rfl))⟩,
  ⟨5449, .support (SupportBatch19.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok15 (by rfl) (by rfl))⟩,
  ⟨5450, .support (SupportBatch19.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok15 (by rfl) (by rfl))⟩,
  ⟨5451, .support (SupportBatch19.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok15 (by rfl) (by rfl))⟩,
  ⟨5452, .support (SupportBatch19.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok15 (by rfl) (by rfl))⟩,
  ⟨5453, .support (SupportBatch19.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok16 (by rfl) (by rfl))⟩,
  ⟨5454, .support (SupportBatch19.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok16 (by rfl) (by rfl))⟩,
  ⟨5455, .support (SupportBatch19.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok16 (by rfl) (by rfl))⟩,
  ⟨5456, .support (SupportBatch19.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok16 (by rfl) (by rfl))⟩,
  ⟨5457, .support (SupportBatch19.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok17 (by rfl) (by rfl))⟩,
  ⟨5458, .support (SupportBatch19.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok17 (by rfl) (by rfl))⟩,
  ⟨5459, .support (SupportBatch19.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok17 (by rfl) (by rfl))⟩,
  ⟨5460, .support (SupportBatch19.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok17 (by rfl) (by rfl))⟩,
  ⟨5461, .support (SupportBatch19.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok18 (by rfl) (by rfl))⟩,
  ⟨5462, .support (SupportBatch19.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok18 (by rfl) (by rfl))⟩,
  ⟨5463, .support (SupportBatch19.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok18 (by rfl) (by rfl))⟩,
  ⟨5464, .support (SupportBatch19.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok18 (by rfl) (by rfl))⟩,
  ⟨5465, .support (SupportBatch19.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok19 (by rfl) (by rfl))⟩,
  ⟨5466, .support (SupportBatch19.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok19 (by rfl) (by rfl))⟩,
  ⟨5467, .support (SupportBatch19.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok19 (by rfl) (by rfl))⟩,
  ⟨5468, .support (SupportBatch19.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok19 (by rfl) (by rfl))⟩,
  ⟨5469, .support (SupportBatch19.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok20 (by rfl) (by rfl))⟩,
  ⟨5470, .support (SupportBatch19.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok20 (by rfl) (by rfl))⟩,
  ⟨5471, .support (SupportBatch19.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok20 (by rfl) (by rfl))⟩,
  ⟨5472, .support (SupportBatch19.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok20 (by rfl) (by rfl))⟩,
  ⟨5473, .support (SupportBatch19.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok21 (by rfl) (by rfl))⟩,
  ⟨5474, .support (SupportBatch19.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok21 (by rfl) (by rfl))⟩,
  ⟨5475, .support (SupportBatch19.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok21 (by rfl) (by rfl))⟩,
  ⟨5477, .support (SupportBatch19.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok21 (by rfl) (by rfl))⟩,
  ⟨5478, .support (SupportBatch19.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok22 (by rfl) (by rfl))⟩,
  ⟨5479, .support (SupportBatch19.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok22 (by rfl) (by rfl))⟩,
  ⟨5480, .support (SupportBatch19.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok22 (by rfl) (by rfl))⟩,
  ⟨5481, .support (SupportBatch19.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok22 (by rfl) (by rfl))⟩,
  ⟨5482, .support (SupportBatch19.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok23 (by rfl) (by rfl))⟩,
  ⟨5483, .support (SupportBatch19.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok23 (by rfl) (by rfl))⟩,
  ⟨5484, .support (SupportBatch19.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok23 (by rfl) (by rfl))⟩,
  ⟨5485, .support (SupportBatch19.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok23 (by rfl) (by rfl))⟩,
  ⟨5486, .support (SupportBatch19.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok24 (by rfl) (by rfl))⟩,
  ⟨5487, .support (SupportBatch19.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok24 (by rfl) (by rfl))⟩,
  ⟨5488, .support (SupportBatch19.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block79.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block79.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes79
