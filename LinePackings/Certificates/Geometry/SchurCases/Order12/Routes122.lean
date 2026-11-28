module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block122
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch29

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes122
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8311, .support (SupportBatch29.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok21 (by rfl) (by rfl))⟩,
  ⟨8312, .positive (stress1Chunk_sound StressBatch2.ok2 8312 (by decide))⟩,
  ⟨8313, .support (SupportBatch29.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok21 (by rfl) (by rfl))⟩,
  ⟨8314, .support (SupportBatch29.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok21 (by rfl) (by rfl))⟩,
  ⟨8315, .positive (stress1Chunk_sound StressBatch2.ok2 8315 (by decide))⟩,
  ⟨8316, .positive (stress1Chunk_sound StressBatch2.ok2 8316 (by decide))⟩,
  ⟨8317, .positive (stress1Chunk_sound StressBatch2.ok2 8317 (by decide))⟩,
  ⟨8318, .positive (stress1Chunk_sound StressBatch2.ok2 8318 (by decide))⟩,
  ⟨8319, .support (SupportBatch29.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok21 (by rfl) (by rfl))⟩,
  ⟨8321, .support (SupportBatch29.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok22 (by rfl) (by rfl))⟩,
  ⟨8322, .support (SupportBatch29.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok22 (by rfl) (by rfl))⟩,
  ⟨8323, .support (SupportBatch29.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok22 (by rfl) (by rfl))⟩,
  ⟨8324, .positive (stress1Chunk_sound StressBatch2.ok2 8324 (by decide))⟩,
  ⟨8325, .support (SupportBatch29.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok22 (by rfl) (by rfl))⟩,
  ⟨8326, .support (SupportBatch29.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok23 (by rfl) (by rfl))⟩,
  ⟨8327, .support (SupportBatch29.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok23 (by rfl) (by rfl))⟩,
  ⟨8328, .positive (stress1Chunk_sound StressBatch2.ok2 8328 (by decide))⟩,
  ⟨8330, .positive (stress1Chunk_sound StressBatch2.ok2 8330 (by decide))⟩,
  ⟨8331, .support (SupportBatch29.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok23 (by rfl) (by rfl))⟩,
  ⟨8332, .support (SupportBatch29.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok23 (by rfl) (by rfl))⟩,
  ⟨8333, .positive (stress1Chunk_sound StressBatch2.ok2 8333 (by decide))⟩,
  ⟨8334, .support (SupportBatch29.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok24 (by rfl) (by rfl))⟩,
  ⟨8335, .support (SupportBatch29.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok24 (by rfl) (by rfl))⟩,
  ⟨8336, .support (SupportBatch29.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok24 (by rfl) (by rfl))⟩,
  ⟨8337, .positive (stress1Chunk_sound StressBatch2.ok2 8337 (by decide))⟩,
  ⟨8338, .positive (stress1Chunk_sound StressBatch2.ok3 8338 (by decide))⟩,
  ⟨8339, .support (SupportBatch29.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok24 (by rfl) (by rfl))⟩,
  ⟨8340, .support (SupportBatch29.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok25 (by rfl) (by rfl))⟩,
  ⟨8341, .support (SupportBatch29.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok25 (by rfl) (by rfl))⟩,
  ⟨8342, .support (SupportBatch29.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok25 (by rfl) (by rfl))⟩,
  ⟨8343, .positive (stress1Chunk_sound StressBatch2.ok3 8343 (by decide))⟩,
  ⟨8344, .support (SupportBatch29.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok25 (by rfl) (by rfl))⟩,
  ⟨8345, .positive (stress1Chunk_sound StressBatch2.ok3 8345 (by decide))⟩,
  ⟨8346, .support (SupportBatch29.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok26 (by rfl) (by rfl))⟩,
  ⟨8347, .support (SupportBatch29.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok26 (by rfl) (by rfl))⟩,
  ⟨8348, .support (SupportBatch29.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok26 (by rfl) (by rfl))⟩,
  ⟨8349, .positive (stress1Chunk_sound StressBatch2.ok3 8349 (by decide))⟩,
  ⟨8350, .positive (stress1Chunk_sound StressBatch2.ok3 8350 (by decide))⟩,
  ⟨8351, .support (SupportBatch29.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok26 (by rfl) (by rfl))⟩,
  ⟨8352, .support (SupportBatch29.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok27 (by rfl) (by rfl))⟩,
  ⟨8353, .support (SupportBatch29.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok27 (by rfl) (by rfl))⟩,
  ⟨8354, .support (SupportBatch29.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok27 (by rfl) (by rfl))⟩,
  ⟨8355, .support (SupportBatch29.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok27 (by rfl) (by rfl))⟩,
  ⟨8356, .positive (stress1Chunk_sound StressBatch2.ok3 8356 (by decide))⟩,
  ⟨8357, .support (SupportBatch29.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok28 (by rfl) (by rfl))⟩,
  ⟨8358, .support (SupportBatch29.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok28 (by rfl) (by rfl))⟩,
  ⟨8359, .positive (stress1Chunk_sound StressBatch2.ok3 8359 (by decide))⟩,
  ⟨8360, .support (SupportBatch29.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok28 (by rfl) (by rfl))⟩,
  ⟨8361, .positive (stress1Chunk_sound StressBatch2.ok3 8361 (by decide))⟩,
  ⟨8362, .support (SupportBatch29.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok28 (by rfl) (by rfl))⟩,
  ⟨8363, .support (SupportBatch29.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok29 (by rfl) (by rfl))⟩,
  ⟨8364, .support (SupportBatch29.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok29 (by rfl) (by rfl))⟩,
  ⟨8365, .support (SupportBatch29.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok29 (by rfl) (by rfl))⟩,
  ⟨8366, .support (SupportBatch29.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok29 (by rfl) (by rfl))⟩,
  ⟨8367, .support (SupportBatch29.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok30 (by rfl) (by rfl))⟩,
  ⟨8368, .support (SupportBatch29.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok30 (by rfl) (by rfl))⟩,
  ⟨8369, .support (SupportBatch29.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok30 (by rfl) (by rfl))⟩,
  ⟨8370, .support (SupportBatch29.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok30 (by rfl) (by rfl))⟩,
  ⟨8371, .support (SupportBatch29.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok31 (by rfl) (by rfl))⟩,
  ⟨8372, .support (SupportBatch29.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok31 (by rfl) (by rfl))⟩,
  ⟨8373, .support (SupportBatch29.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok31 (by rfl) (by rfl))⟩,
  ⟨8374, .positive (stress1Chunk_sound StressBatch2.ok3 8374 (by decide))⟩,
  ⟨8375, .positive (stress1Chunk_sound StressBatch2.ok3 8375 (by decide))⟩,
  ⟨8376, .positive (stress1Chunk_sound StressBatch2.ok3 8376 (by decide))⟩,
  ⟨8377, .positive (stress1Chunk_sound StressBatch2.ok3 8377 (by decide))⟩,
  ⟨8378, .support (SupportBatch29.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok31 (by rfl) (by rfl))⟩,
  ⟨8379, .support (SupportBatch29.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok32 (by rfl) (by rfl))⟩,
  ⟨8380, .support (SupportBatch29.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok32 (by rfl) (by rfl))⟩,
  ⟨8381, .support (SupportBatch29.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok32 (by rfl) (by rfl))⟩,
  ⟨8382, .positive (stress1Chunk_sound StressBatch2.ok3 8382 (by decide))⟩,
  ⟨8383, .support (SupportBatch29.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok32 (by rfl) (by rfl))⟩,
  ⟨8384, .support (SupportBatch29.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok33 (by rfl) (by rfl))⟩,
  ⟨8385, .support (SupportBatch29.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok33 (by rfl) (by rfl))⟩,
  ⟨8387, .support (SupportBatch29.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok33 (by rfl) (by rfl))⟩,
  ⟨8388, .support (SupportBatch29.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok33 (by rfl) (by rfl))⟩,
  ⟨8389, .support (SupportBatch29.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok34 (by rfl) (by rfl))⟩,
  ⟨8390, .support (SupportBatch29.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok34 (by rfl) (by rfl))⟩,
  ⟨8391, .support (SupportBatch29.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok34 (by rfl) (by rfl))⟩,
  ⟨8392, .support (SupportBatch29.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block122.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block122.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes122
