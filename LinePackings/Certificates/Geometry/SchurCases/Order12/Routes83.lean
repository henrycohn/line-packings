module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block83
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch20

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes83
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5667, .support (SupportBatch20.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok13 (by rfl) (by rfl))⟩,
  ⟨5668, .support (SupportBatch20.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok13 (by rfl) (by rfl))⟩,
  ⟨5669, .support (SupportBatch20.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok14 (by rfl) (by rfl))⟩,
  ⟨5670, .support (SupportBatch20.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok14 (by rfl) (by rfl))⟩,
  ⟨5671, .support (SupportBatch20.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok14 (by rfl) (by rfl))⟩,
  ⟨5672, .support (SupportBatch20.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok14 (by rfl) (by rfl))⟩,
  ⟨5673, .support (SupportBatch20.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok15 (by rfl) (by rfl))⟩,
  ⟨5675, .support (SupportBatch20.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok15 (by rfl) (by rfl))⟩,
  ⟨5676, .support (SupportBatch20.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok15 (by rfl) (by rfl))⟩,
  ⟨5677, .support (SupportBatch20.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok16 (by rfl) (by rfl))⟩,
  ⟨5678, .positive (stress1Chunk_sound StressBatch1.ok9 5678 (by decide))⟩,
  ⟨5679, .support (SupportBatch20.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok16 (by rfl) (by rfl))⟩,
  ⟨5680, .positive (stress1Chunk_sound StressBatch1.ok9 5680 (by decide))⟩,
  ⟨5681, .positive (stress1Chunk_sound StressBatch1.ok9 5681 (by decide))⟩,
  ⟨5682, .support (SupportBatch20.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok16 (by rfl) (by rfl))⟩,
  ⟨5683, .support (SupportBatch20.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok16 (by rfl) (by rfl))⟩,
  ⟨5684, .support (SupportBatch20.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok17 (by rfl) (by rfl))⟩,
  ⟨5685, .support (SupportBatch20.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok17 (by rfl) (by rfl))⟩,
  ⟨5686, .support (SupportBatch20.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok17 (by rfl) (by rfl))⟩,
  ⟨5687, .support (SupportBatch20.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok17 (by rfl) (by rfl))⟩,
  ⟨5693, .support (SupportBatch20.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok19 (by rfl) (by rfl))⟩,
  ⟨5694, .support (SupportBatch20.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok19 (by rfl) (by rfl))⟩,
  ⟨5695, .support (SupportBatch20.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok19 (by rfl) (by rfl))⟩,
  ⟨5696, .support (SupportBatch20.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok19 (by rfl) (by rfl))⟩,
  ⟨5697, .support (SupportBatch20.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok20 (by rfl) (by rfl))⟩,
  ⟨5698, .support (SupportBatch20.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok20 (by rfl) (by rfl))⟩,
  ⟨5699, .support (SupportBatch20.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok20 (by rfl) (by rfl))⟩,
  ⟨5700, .support (SupportBatch20.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok20 (by rfl) (by rfl))⟩,
  ⟨5701, .support (SupportBatch20.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok21 (by rfl) (by rfl))⟩,
  ⟨5702, .support (SupportBatch20.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok21 (by rfl) (by rfl))⟩,
  ⟨5704, .support (SupportBatch20.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok21 (by rfl) (by rfl))⟩,
  ⟨5705, .support (SupportBatch20.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok21 (by rfl) (by rfl))⟩,
  ⟨5706, .support (SupportBatch20.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok22 (by rfl) (by rfl))⟩,
  ⟨5707, .support (SupportBatch20.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok22 (by rfl) (by rfl))⟩,
  ⟨5708, .support (SupportBatch20.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok22 (by rfl) (by rfl))⟩,
  ⟨5709, .support (SupportBatch20.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok22 (by rfl) (by rfl))⟩,
  ⟨5710, .support (SupportBatch20.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok23 (by rfl) (by rfl))⟩,
  ⟨5711, .support (SupportBatch20.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok23 (by rfl) (by rfl))⟩,
  ⟨5712, .support (SupportBatch20.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok23 (by rfl) (by rfl))⟩,
  ⟨5713, .support (SupportBatch20.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok23 (by rfl) (by rfl))⟩,
  ⟨5715, .support (SupportBatch20.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok24 (by rfl) (by rfl))⟩,
  ⟨5716, .support (SupportBatch20.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok24 (by rfl) (by rfl))⟩,
  ⟨5717, .support (SupportBatch20.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok24 (by rfl) (by rfl))⟩,
  ⟨5718, .support (SupportBatch20.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok24 (by rfl) (by rfl))⟩,
  ⟨5719, .support (SupportBatch20.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok25 (by rfl) (by rfl))⟩,
  ⟨5720, .support (SupportBatch20.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok25 (by rfl) (by rfl))⟩,
  ⟨5721, .support (SupportBatch20.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block83.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block83.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes83
