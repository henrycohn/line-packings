module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block80
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch19

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes80
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5489, .support (SupportBatch19.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok24 (by rfl) (by rfl))⟩,
  ⟨5490, .support (SupportBatch19.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok25 (by rfl) (by rfl))⟩,
  ⟨5492, .support (SupportBatch19.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok25 (by rfl) (by rfl))⟩,
  ⟨5493, .support (SupportBatch19.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok25 (by rfl) (by rfl))⟩,
  ⟨5494, .support (SupportBatch19.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok26 (by rfl) (by rfl))⟩,
  ⟨5495, .positive (stress1Chunk_sound StressBatch1.ok8 5495 (by decide))⟩,
  ⟨5496, .positive (stress1Chunk_sound StressBatch1.ok8 5496 (by decide))⟩,
  ⟨5497, .positive (stress1Chunk_sound StressBatch1.ok8 5497 (by decide))⟩,
  ⟨5499, .positive (stress1Chunk_sound StressBatch1.ok8 5499 (by decide))⟩,
  ⟨5500, .support (SupportBatch19.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok26 (by rfl) (by rfl))⟩,
  ⟨5501, .support (SupportBatch19.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok26 (by rfl) (by rfl))⟩,
  ⟨5502, .support (SupportBatch19.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok26 (by rfl) (by rfl))⟩,
  ⟨5503, .positive (stress1Chunk_sound StressBatch1.ok8 5503 (by decide))⟩,
  ⟨5504, .positive (stress1Chunk_sound StressBatch1.ok8 5504 (by decide))⟩,
  ⟨5505, .support (SupportBatch19.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok27 (by rfl) (by rfl))⟩,
  ⟨5506, .support (SupportBatch19.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok27 (by rfl) (by rfl))⟩,
  ⟨5507, .positive (stress1Chunk_sound StressBatch1.ok8 5507 (by decide))⟩,
  ⟨5508, .support (SupportBatch19.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok27 (by rfl) (by rfl))⟩,
  ⟨5509, .support (SupportBatch19.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok27 (by rfl) (by rfl))⟩,
  ⟨5510, .support (SupportBatch19.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok28 (by rfl) (by rfl))⟩,
  ⟨5511, .support (SupportBatch19.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok28 (by rfl) (by rfl))⟩,
  ⟨5512, .support (SupportBatch19.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok28 (by rfl) (by rfl))⟩,
  ⟨5513, .support (SupportBatch19.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok28 (by rfl) (by rfl))⟩,
  ⟨5514, .support (SupportBatch19.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok29 (by rfl) (by rfl))⟩,
  ⟨5515, .support (SupportBatch19.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok29 (by rfl) (by rfl))⟩,
  ⟨5516, .support (SupportBatch19.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok29 (by rfl) (by rfl))⟩,
  ⟨5517, .support (SupportBatch19.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok29 (by rfl) (by rfl))⟩,
  ⟨5518, .support (SupportBatch19.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok30 (by rfl) (by rfl))⟩,
  ⟨5519, .support (SupportBatch19.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok30 (by rfl) (by rfl))⟩,
  ⟨5520, .support (SupportBatch19.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok30 (by rfl) (by rfl))⟩,
  ⟨5521, .support (SupportBatch19.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok30 (by rfl) (by rfl))⟩,
  ⟨5522, .support (SupportBatch19.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok31 (by rfl) (by rfl))⟩,
  ⟨5523, .support (SupportBatch19.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok31 (by rfl) (by rfl))⟩,
  ⟨5525, .support (SupportBatch19.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok31 (by rfl) (by rfl))⟩,
  ⟨5526, .support (SupportBatch19.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok31 (by rfl) (by rfl))⟩,
  ⟨5527, .support (SupportBatch19.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok32 (by rfl) (by rfl))⟩,
  ⟨5528, .support (SupportBatch19.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok32 (by rfl) (by rfl))⟩,
  ⟨5529, .support (SupportBatch19.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok32 (by rfl) (by rfl))⟩,
  ⟨5530, .support (SupportBatch19.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok32 (by rfl) (by rfl))⟩,
  ⟨5531, .support (SupportBatch19.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok33 (by rfl) (by rfl))⟩,
  ⟨5532, .support (SupportBatch19.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok33 (by rfl) (by rfl))⟩,
  ⟨5533, .support (SupportBatch19.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok33 (by rfl) (by rfl))⟩,
  ⟨5534, .support (SupportBatch19.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok33 (by rfl) (by rfl))⟩,
  ⟨5535, .support (SupportBatch19.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok34 (by rfl) (by rfl))⟩,
  ⟨5536, .support (SupportBatch19.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok34 (by rfl) (by rfl))⟩,
  ⟨5537, .support (SupportBatch19.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok34 (by rfl) (by rfl))⟩,
  ⟨5538, .support (SupportBatch19.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok34 (by rfl) (by rfl))⟩,
  ⟨5539, .support (SupportBatch19.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok35 (by rfl) (by rfl))⟩,
  ⟨5541, .support (SupportBatch19.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok35 (by rfl) (by rfl))⟩,
  ⟨5542, .support (SupportBatch19.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block80.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block80.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes80
