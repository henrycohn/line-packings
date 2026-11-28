module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block78
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch25

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes78
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨12321, .support (SupportBatch25.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok26 (by rfl) (by rfl))⟩,
  ⟨12323, .support (SupportBatch25.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok26 (by rfl) (by rfl))⟩,
  ⟨12324, .support (SupportBatch25.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok27 (by rfl) (by rfl))⟩,
  ⟨12326, .support (SupportBatch25.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok27 (by rfl) (by rfl))⟩,
  ⟨12330, .support (SupportBatch25.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok27 (by rfl) (by rfl))⟩,
  ⟨12332, .support (SupportBatch25.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok27 (by rfl) (by rfl))⟩,
  ⟨12334, .support (SupportBatch25.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok28 (by rfl) (by rfl))⟩,
  ⟨12335, .support (SupportBatch25.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok28 (by rfl) (by rfl))⟩,
  ⟨12336, .support (SupportBatch25.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok28 (by rfl) (by rfl))⟩,
  ⟨12345, .support (SupportBatch25.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok28 (by rfl) (by rfl))⟩,
  ⟨12347, .support (SupportBatch25.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok29 (by rfl) (by rfl))⟩,
  ⟨12348, .support (SupportBatch25.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok29 (by rfl) (by rfl))⟩,
  ⟨12350, .support (SupportBatch25.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok29 (by rfl) (by rfl))⟩,
  ⟨12359, .positive (stress1Chunk_sound StressBatch1.ok13 12359 (by decide))⟩,
  ⟨12360, .support (SupportBatch25.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok29 (by rfl) (by rfl))⟩,
  ⟨12361, .support (SupportBatch25.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok30 (by rfl) (by rfl))⟩,
  ⟨12362, .support (SupportBatch25.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok30 (by rfl) (by rfl))⟩,
  ⟨12365, .support (SupportBatch25.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok30 (by rfl) (by rfl))⟩,
  ⟨12367, .positive (stress1Chunk_sound StressBatch1.ok13 12367 (by decide))⟩,
  ⟨12368, .support (SupportBatch25.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok31 (by rfl) (by rfl))⟩,
  ⟨12369, .support (SupportBatch25.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok31 (by rfl) (by rfl))⟩,
  ⟨12370, .support (SupportBatch25.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok31 (by rfl) (by rfl))⟩,
  ⟨12374, .support (SupportBatch25.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok31 (by rfl) (by rfl))⟩,
  ⟨12376, .support (SupportBatch25.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok32 (by rfl) (by rfl))⟩,
  ⟨12377, .support (SupportBatch25.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok32 (by rfl) (by rfl))⟩,
  ⟨12378, .support (SupportBatch25.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok32 (by rfl) (by rfl))⟩,
  ⟨12379, .support (SupportBatch25.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok32 (by rfl) (by rfl))⟩,
  ⟨12381, .support (SupportBatch25.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok33 (by rfl) (by rfl))⟩,
  ⟨12385, .support (SupportBatch25.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok33 (by rfl) (by rfl))⟩,
  ⟨12392, .support (SupportBatch25.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok33 (by rfl) (by rfl))⟩,
  ⟨12403, .support (SupportBatch25.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok33 (by rfl) (by rfl))⟩,
  ⟨12405, .support (SupportBatch25.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok34 (by rfl) (by rfl))⟩,
  ⟨12409, .support (SupportBatch25.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok34 (by rfl) (by rfl))⟩,
  ⟨12420, .support (SupportBatch25.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok34 (by rfl) (by rfl))⟩,
  ⟨12425, .support (SupportBatch25.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok35 (by rfl) (by rfl))⟩,
  ⟨12427, .support (SupportBatch25.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok35 (by rfl) (by rfl))⟩,
  ⟨12428, .support (SupportBatch25.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok35 (by rfl) (by rfl))⟩,
  ⟨12432, .support (SupportBatch25.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok35 (by rfl) (by rfl))⟩,
  ⟨12436, .support (SupportBatch25.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok36 (by rfl) (by rfl))⟩,
  ⟨12437, .support (SupportBatch25.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok36 (by rfl) (by rfl))⟩,
  ⟨12443, .support (SupportBatch25.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok36 (by rfl) (by rfl))⟩,
  ⟨12445, .support (SupportBatch25.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok36 (by rfl) (by rfl))⟩,
  ⟨12458, .support (SupportBatch25.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok37 (by rfl) (by rfl))⟩,
  ⟨12459, .support (SupportBatch25.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok37 (by rfl) (by rfl))⟩,
  ⟨12462, .support (SupportBatch25.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok37 (by rfl) (by rfl))⟩,
  ⟨12464, .support (SupportBatch25.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok37 (by rfl) (by rfl))⟩,
  ⟨12465, .support (SupportBatch25.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok38 (by rfl) (by rfl))⟩,
  ⟨12466, .support (SupportBatch25.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok38 (by rfl) (by rfl))⟩,
  ⟨12468, .support (SupportBatch25.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok38 (by rfl) (by rfl))⟩,
  ⟨12469, .support (SupportBatch25.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok38 (by rfl) (by rfl))⟩,
  ⟨12481, .support (SupportBatch25.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok39 (by rfl) (by rfl))⟩,
  ⟨12483, .support (SupportBatch25.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok39 (by rfl) (by rfl))⟩,
  ⟨12488, .support (SupportBatch25.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok39 (by rfl) (by rfl))⟩,
  ⟨12491, .support (SupportBatch25.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok40 (by rfl) (by rfl))⟩,
  ⟨12496, .support (SupportBatch25.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok40 (by rfl) (by rfl))⟩,
  ⟨12500, .support (SupportBatch25.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok41 (by rfl) (by rfl))⟩,
  ⟨12502, .support (SupportBatch25.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok41 (by rfl) (by rfl))⟩,
  ⟨12503, .support (SupportBatch25.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok41 (by rfl) (by rfl))⟩,
  ⟨12506, .support (SupportBatch25.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok41 (by rfl) (by rfl))⟩,
  ⟨12508, .support (SupportBatch25.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok42 (by rfl) (by rfl))⟩,
  ⟨12509, .support (SupportBatch25.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok42 (by rfl) (by rfl))⟩,
  ⟨12519, .support (SupportBatch25.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok42 (by rfl) (by rfl))⟩,
  ⟨12523, .support (SupportBatch25.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok42 (by rfl) (by rfl))⟩,
  ⟨12525, .support (SupportBatch25.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok43 (by rfl) (by rfl))⟩,
  ⟨12526, .support (SupportBatch25.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok43 (by rfl) (by rfl))⟩,
  ⟨12531, .support (SupportBatch25.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok43 (by rfl) (by rfl))⟩,
  ⟨12533, .positive (stress1Chunk_sound StressBatch1.ok13 12533 (by decide))⟩,
  ⟨12534, .support (SupportBatch25.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok44 (by rfl) (by rfl))⟩,
  ⟨12535, .support (SupportBatch25.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok44 (by rfl) (by rfl))⟩,
  ⟨12536, .support (SupportBatch25.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok44 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block78.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block78.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes78
