module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block76
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch18

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes76
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5261, .support (SupportBatch18.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok25 (by rfl) (by rfl))⟩,
  ⟨5262, .support (SupportBatch18.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok25 (by rfl) (by rfl))⟩,
  ⟨5263, .support (SupportBatch18.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok25 (by rfl) (by rfl))⟩,
  ⟨5264, .support (SupportBatch18.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok26 (by rfl) (by rfl))⟩,
  ⟨5265, .support (SupportBatch18.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok26 (by rfl) (by rfl))⟩,
  ⟨5266, .support (SupportBatch18.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok26 (by rfl) (by rfl))⟩,
  ⟨5267, .support (SupportBatch18.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok26 (by rfl) (by rfl))⟩,
  ⟨5268, .support (SupportBatch18.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok27 (by rfl) (by rfl))⟩,
  ⟨5269, .support (SupportBatch18.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok27 (by rfl) (by rfl))⟩,
  ⟨5270, .support (SupportBatch18.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok27 (by rfl) (by rfl))⟩,
  ⟨5271, .support (SupportBatch18.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok27 (by rfl) (by rfl))⟩,
  ⟨5272, .support (SupportBatch18.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok28 (by rfl) (by rfl))⟩,
  ⟨5273, .support (SupportBatch18.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok28 (by rfl) (by rfl))⟩,
  ⟨5274, .support (SupportBatch18.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok28 (by rfl) (by rfl))⟩,
  ⟨5275, .support (SupportBatch18.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok28 (by rfl) (by rfl))⟩,
  ⟨5276, .support (SupportBatch18.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok29 (by rfl) (by rfl))⟩,
  ⟨5277, .support (SupportBatch18.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok29 (by rfl) (by rfl))⟩,
  ⟨5278, .support (SupportBatch18.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok29 (by rfl) (by rfl))⟩,
  ⟨5279, .support (SupportBatch18.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok29 (by rfl) (by rfl))⟩,
  ⟨5280, .positive (stress1Chunk_sound StressBatch1.ok6 5280 (by decide))⟩,
  ⟨5281, .support (SupportBatch18.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok30 (by rfl) (by rfl))⟩,
  ⟨5282, .positive (stress1Chunk_sound StressBatch1.ok6 5282 (by decide))⟩,
  ⟨5283, .support (SupportBatch18.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok30 (by rfl) (by rfl))⟩,
  ⟨5284, .support (SupportBatch18.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok30 (by rfl) (by rfl))⟩,
  ⟨5285, .support (SupportBatch18.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok30 (by rfl) (by rfl))⟩,
  ⟨5286, .support (SupportBatch18.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok31 (by rfl) (by rfl))⟩,
  ⟨5287, .support (SupportBatch18.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok31 (by rfl) (by rfl))⟩,
  ⟨5288, .support (SupportBatch18.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok31 (by rfl) (by rfl))⟩,
  ⟨5289, .support (SupportBatch18.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok31 (by rfl) (by rfl))⟩,
  ⟨5291, .support (SupportBatch18.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok32 (by rfl) (by rfl))⟩,
  ⟨5292, .support (SupportBatch18.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok32 (by rfl) (by rfl))⟩,
  ⟨5293, .support (SupportBatch18.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok32 (by rfl) (by rfl))⟩,
  ⟨5294, .support (SupportBatch18.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok32 (by rfl) (by rfl))⟩,
  ⟨5295, .support (SupportBatch18.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok33 (by rfl) (by rfl))⟩,
  ⟨5296, .support (SupportBatch18.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok33 (by rfl) (by rfl))⟩,
  ⟨5297, .support (SupportBatch18.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok33 (by rfl) (by rfl))⟩,
  ⟨5298, .support (SupportBatch18.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok33 (by rfl) (by rfl))⟩,
  ⟨5299, .support (SupportBatch18.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok34 (by rfl) (by rfl))⟩,
  ⟨5300, .positive (stress1Chunk_sound StressBatch1.ok6 5300 (by decide))⟩,
  ⟨5301, .positive (stress1Chunk_sound StressBatch1.ok6 5301 (by decide))⟩,
  ⟨5302, .positive (stress1Chunk_sound StressBatch1.ok7 5302 (by decide))⟩,
  ⟨5303, .support (SupportBatch18.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok34 (by rfl) (by rfl))⟩,
  ⟨5304, .positive (stress1Chunk_sound StressBatch1.ok7 5304 (by decide))⟩,
  ⟨5305, .support (SupportBatch18.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok34 (by rfl) (by rfl))⟩,
  ⟨5306, .support (SupportBatch18.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok34 (by rfl) (by rfl))⟩,
  ⟨5307, .support (SupportBatch18.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok35 (by rfl) (by rfl))⟩,
  ⟨5308, .support (SupportBatch18.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok35 (by rfl) (by rfl))⟩,
  ⟨5309, .support (SupportBatch18.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block76.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block76.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes76
