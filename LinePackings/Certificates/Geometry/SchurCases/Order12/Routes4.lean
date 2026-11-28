module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block4
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes4
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨355, .support (SupportBatch1.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok12 (by rfl) (by rfl))⟩,
  ⟨356, .support (SupportBatch1.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok12 (by rfl) (by rfl))⟩,
  ⟨357, .support (SupportBatch1.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok12 (by rfl) (by rfl))⟩,
  ⟨358, .support (SupportBatch1.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok12 (by rfl) (by rfl))⟩,
  ⟨359, .positive (stress1Chunk_sound StressBatch0.ok4 359 (by decide))⟩,
  ⟨360, .positive (stress1Chunk_sound StressBatch0.ok4 360 (by decide))⟩,
  ⟨361, .positive (stress1Chunk_sound StressBatch0.ok4 361 (by decide))⟩,
  ⟨362, .support (SupportBatch1.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok13 (by rfl) (by rfl))⟩,
  ⟨363, .support (SupportBatch1.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok13 (by rfl) (by rfl))⟩,
  ⟨366, .support (SupportBatch1.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok13 (by rfl) (by rfl))⟩,
  ⟨367, .positive (stress1Chunk_sound StressBatch0.ok4 367 (by decide))⟩,
  ⟨368, .positive (stress1Chunk_sound StressBatch0.ok4 368 (by decide))⟩,
  ⟨369, .positive (stress1Chunk_sound StressBatch0.ok4 369 (by decide))⟩,
  ⟨370, .support (SupportBatch1.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok13 (by rfl) (by rfl))⟩,
  ⟨371, .support (SupportBatch1.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok14 (by rfl) (by rfl))⟩,
  ⟨372, .support (SupportBatch1.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok14 (by rfl) (by rfl))⟩,
  ⟨373, .positive (stress1Chunk_sound StressBatch0.ok4 373 (by decide))⟩,
  ⟨374, .support (SupportBatch1.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok14 (by rfl) (by rfl))⟩,
  ⟨375, .support (SupportBatch1.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok14 (by rfl) (by rfl))⟩,
  ⟨376, .support (SupportBatch1.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok15 (by rfl) (by rfl))⟩,
  ⟨377, .support (SupportBatch1.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok15 (by rfl) (by rfl))⟩,
  ⟨378, .support (SupportBatch1.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok15 (by rfl) (by rfl))⟩,
  ⟨379, .support (SupportBatch1.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok15 (by rfl) (by rfl))⟩,
  ⟨380, .support (SupportBatch1.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok16 (by rfl) (by rfl))⟩,
  ⟨381, .positive (stress1Chunk_sound StressBatch0.ok4 381 (by decide))⟩,
  ⟨382, .positive (stress1Chunk_sound StressBatch0.ok4 382 (by decide))⟩,
  ⟨383, .support (SupportBatch1.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok16 (by rfl) (by rfl))⟩,
  ⟨384, .positive (stress1Chunk_sound StressBatch0.ok4 384 (by decide))⟩,
  ⟨385, .support (SupportBatch1.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok16 (by rfl) (by rfl))⟩,
  ⟨386, .support (SupportBatch1.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok16 (by rfl) (by rfl))⟩,
  ⟨387, .support (SupportBatch1.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok17 (by rfl) (by rfl))⟩,
  ⟨388, .support (SupportBatch1.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok17 (by rfl) (by rfl))⟩,
  ⟨389, .support (SupportBatch1.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok17 (by rfl) (by rfl))⟩,
  ⟨390, .positive (stress1Chunk_sound StressBatch0.ok4 390 (by decide))⟩,
  ⟨391, .support (SupportBatch1.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok17 (by rfl) (by rfl))⟩,
  ⟨392, .support (SupportBatch1.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok18 (by rfl) (by rfl))⟩,
  ⟨393, .support (SupportBatch1.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok18 (by rfl) (by rfl))⟩,
  ⟨394, .support (SupportBatch1.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok18 (by rfl) (by rfl))⟩,
  ⟨395, .positive (stress1Chunk_sound StressBatch0.ok4 395 (by decide))⟩,
  ⟨396, .support (SupportBatch1.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok18 (by rfl) (by rfl))⟩,
  ⟨397, .support (SupportBatch1.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok19 (by rfl) (by rfl))⟩,
  ⟨398, .support (SupportBatch1.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok19 (by rfl) (by rfl))⟩,
  ⟨399, .support (SupportBatch1.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok19 (by rfl) (by rfl))⟩,
  ⟨400, .support (SupportBatch1.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok19 (by rfl) (by rfl))⟩,
  ⟨402, .positive (stress1Chunk_sound StressBatch0.ok4 402 (by decide))⟩,
  ⟨403, .support (SupportBatch1.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok20 (by rfl) (by rfl))⟩,
  ⟨404, .support (SupportBatch1.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok20 (by rfl) (by rfl))⟩,
  ⟨405, .support (SupportBatch1.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok20 (by rfl) (by rfl))⟩,
  ⟨406, .support (SupportBatch1.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok20 (by rfl) (by rfl))⟩,
  ⟨407, .positive (stress1Chunk_sound StressBatch0.ok4 407 (by decide))⟩,
  ⟨408, .positive (stress1Chunk_sound StressBatch0.ok4 408 (by decide))⟩,
  ⟨409, .support (SupportBatch1.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok21 (by rfl) (by rfl))⟩,
  ⟨410, .support (SupportBatch1.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok21 (by rfl) (by rfl))⟩,
  ⟨411, .support (SupportBatch1.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok21 (by rfl) (by rfl))⟩,
  ⟨412, .support (SupportBatch1.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok21 (by rfl) (by rfl))⟩,
  ⟨413, .support (SupportBatch1.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok22 (by rfl) (by rfl))⟩,
  ⟨414, .support (SupportBatch1.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok22 (by rfl) (by rfl))⟩,
  ⟨415, .support (SupportBatch1.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok22 (by rfl) (by rfl))⟩,
  ⟨416, .support (SupportBatch1.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok22 (by rfl) (by rfl))⟩,
  ⟨417, .support (SupportBatch1.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok23 (by rfl) (by rfl))⟩,
  ⟨419, .support (SupportBatch1.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok23 (by rfl) (by rfl))⟩,
  ⟨420, .support (SupportBatch1.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok23 (by rfl) (by rfl))⟩,
  ⟨421, .positive (stress1Chunk_sound StressBatch0.ok5 421 (by decide))⟩,
  ⟨422, .support (SupportBatch1.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok23 (by rfl) (by rfl))⟩,
  ⟨423, .support (SupportBatch1.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok24 (by rfl) (by rfl))⟩,
  ⟨424, .support (SupportBatch1.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok24 (by rfl) (by rfl))⟩,
  ⟨425, .support (SupportBatch1.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok24 (by rfl) (by rfl))⟩,
  ⟨426, .support (SupportBatch1.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok24 (by rfl) (by rfl))⟩,
  ⟨427, .support (SupportBatch1.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok25 (by rfl) (by rfl))⟩,
  ⟨428, .support (SupportBatch1.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok25 (by rfl) (by rfl))⟩,
  ⟨429, .support (SupportBatch1.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok25 (by rfl) (by rfl))⟩,
  ⟨430, .support (SupportBatch1.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok25 (by rfl) (by rfl))⟩,
  ⟨431, .support (SupportBatch1.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok26 (by rfl) (by rfl))⟩,
  ⟨432, .support (SupportBatch1.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok26 (by rfl) (by rfl))⟩,
  ⟨433, .support (SupportBatch1.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok26 (by rfl) (by rfl))⟩,
  ⟨434, .support (SupportBatch1.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok26 (by rfl) (by rfl))⟩,
  ⟨435, .support (SupportBatch1.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok27 (by rfl) (by rfl))⟩,
  ⟨436, .support (SupportBatch1.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok27 (by rfl) (by rfl))⟩,
  ⟨437, .support (SupportBatch1.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok27 (by rfl) (by rfl))⟩,
  ⟨438, .support (SupportBatch1.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block4.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block4.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes4
