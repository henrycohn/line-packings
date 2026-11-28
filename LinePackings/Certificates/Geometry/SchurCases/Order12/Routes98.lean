module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block98
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch23

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes98
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6449, .support (SupportBatch23.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok12 (by rfl) (by rfl))⟩,
  ⟨6450, .support (SupportBatch23.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok12 (by rfl) (by rfl))⟩,
  ⟨6451, .support (SupportBatch23.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok12 (by rfl) (by rfl))⟩,
  ⟨6452, .support (SupportBatch23.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok13 (by rfl) (by rfl))⟩,
  ⟨6453, .support (SupportBatch23.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok13 (by rfl) (by rfl))⟩,
  ⟨6454, .support (SupportBatch23.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok13 (by rfl) (by rfl))⟩,
  ⟨6456, .support (SupportBatch23.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok13 (by rfl) (by rfl))⟩,
  ⟨6457, .support (SupportBatch23.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok14 (by rfl) (by rfl))⟩,
  ⟨6458, .support (SupportBatch23.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok14 (by rfl) (by rfl))⟩,
  ⟨6459, .support (SupportBatch23.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok14 (by rfl) (by rfl))⟩,
  ⟨6461, .positive (stress1Chunk_sound StressBatch1.ok11 6461 (by decide))⟩,
  ⟨6462, .support (SupportBatch23.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok14 (by rfl) (by rfl))⟩,
  ⟨6463, .support (SupportBatch23.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok15 (by rfl) (by rfl))⟩,
  ⟨6464, .support (SupportBatch23.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok15 (by rfl) (by rfl))⟩,
  ⟨6465, .positive (stress1Chunk_sound StressBatch1.ok11 6465 (by decide))⟩,
  ⟨6466, .support (SupportBatch23.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok15 (by rfl) (by rfl))⟩,
  ⟨6467, .support (SupportBatch23.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok15 (by rfl) (by rfl))⟩,
  ⟨6468, .support (SupportBatch23.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok16 (by rfl) (by rfl))⟩,
  ⟨6469, .support (SupportBatch23.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok16 (by rfl) (by rfl))⟩,
  ⟨6470, .support (SupportBatch23.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok16 (by rfl) (by rfl))⟩,
  ⟨6471, .support (SupportBatch23.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok16 (by rfl) (by rfl))⟩,
  ⟨6472, .support (SupportBatch23.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok17 (by rfl) (by rfl))⟩,
  ⟨6473, .support (SupportBatch23.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok17 (by rfl) (by rfl))⟩,
  ⟨6474, .support (SupportBatch23.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok17 (by rfl) (by rfl))⟩,
  ⟨6475, .support (SupportBatch23.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok17 (by rfl) (by rfl))⟩,
  ⟨6477, .support (SupportBatch23.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok18 (by rfl) (by rfl))⟩,
  ⟨6484, .support (SupportBatch23.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok18 (by rfl) (by rfl))⟩,
  ⟨6486, .support (SupportBatch23.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok18 (by rfl) (by rfl))⟩,
  ⟨6487, .support (SupportBatch23.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok18 (by rfl) (by rfl))⟩,
  ⟨6488, .support (SupportBatch23.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok19 (by rfl) (by rfl))⟩,
  ⟨6492, .support (SupportBatch23.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok19 (by rfl) (by rfl))⟩,
  ⟨6493, .support (SupportBatch23.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok19 (by rfl) (by rfl))⟩,
  ⟨6500, .support (SupportBatch23.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok20 (by rfl) (by rfl))⟩,
  ⟨6501, .support (SupportBatch23.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok20 (by rfl) (by rfl))⟩,
  ⟨6512, .support (SupportBatch23.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok20 (by rfl) (by rfl))⟩,
  ⟨6518, .support (SupportBatch23.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok21 (by rfl) (by rfl))⟩,
  ⟨6519, .support (SupportBatch23.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok21 (by rfl) (by rfl))⟩,
  ⟨6520, .support (SupportBatch23.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok21 (by rfl) (by rfl))⟩,
  ⟨6521, .support (SupportBatch23.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok21 (by rfl) (by rfl))⟩,
  ⟨6522, .support (SupportBatch23.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok22 (by rfl) (by rfl))⟩,
  ⟨6523, .support (SupportBatch23.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok22 (by rfl) (by rfl))⟩,
  ⟨6524, .support (SupportBatch23.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok22 (by rfl) (by rfl))⟩,
  ⟨6526, .support (SupportBatch23.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok22 (by rfl) (by rfl))⟩,
  ⟨6527, .support (SupportBatch23.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok23 (by rfl) (by rfl))⟩,
  ⟨6528, .support (SupportBatch23.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok23 (by rfl) (by rfl))⟩,
  ⟨6529, .support (SupportBatch23.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok23 (by rfl) (by rfl))⟩,
  ⟨6530, .support (SupportBatch23.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok23 (by rfl) (by rfl))⟩,
  ⟨6531, .support (SupportBatch23.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok24 (by rfl) (by rfl))⟩,
  ⟨6532, .support (SupportBatch23.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok24 (by rfl) (by rfl))⟩,
  ⟨6533, .support (SupportBatch23.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block98.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block98.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes98
