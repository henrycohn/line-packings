module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block192
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch41

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes192
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11404, .support (SupportBatch41.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok32 (by rfl) (by rfl))⟩,
  ⟨11405, .support (SupportBatch41.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok32 (by rfl) (by rfl))⟩,
  ⟨11406, .support (SupportBatch41.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok32 (by rfl) (by rfl))⟩,
  ⟨11407, .positive (stress1Chunk_sound StressBatch2.ok8 11407 (by decide))⟩,
  ⟨11408, .support (SupportBatch41.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok32 (by rfl) (by rfl))⟩,
  ⟨11409, .support (SupportBatch41.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok33 (by rfl) (by rfl))⟩,
  ⟨11411, .support (SupportBatch41.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok33 (by rfl) (by rfl))⟩,
  ⟨11413, .support (SupportBatch41.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok34 (by rfl) (by rfl))⟩,
  ⟨11414, .support (SupportBatch41.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok34 (by rfl) (by rfl))⟩,
  ⟨11415, .support (SupportBatch41.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok34 (by rfl) (by rfl))⟩,
  ⟨11417, .support (SupportBatch41.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok35 (by rfl) (by rfl))⟩,
  ⟨11418, .support (SupportBatch41.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok35 (by rfl) (by rfl))⟩,
  ⟨11420, .support (SupportBatch41.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok35 (by rfl) (by rfl))⟩,
  ⟨11421, .support (SupportBatch41.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok36 (by rfl) (by rfl))⟩,
  ⟨11422, .support (SupportBatch41.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok36 (by rfl) (by rfl))⟩,
  ⟨11423, .support (SupportBatch41.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok36 (by rfl) (by rfl))⟩,
  ⟨11424, .support (SupportBatch41.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok36 (by rfl) (by rfl))⟩,
  ⟨11425, .support (SupportBatch41.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok37 (by rfl) (by rfl))⟩,
  ⟨11426, .positive (stress1Chunk_sound StressBatch2.ok8 11426 (by decide))⟩,
  ⟨11427, .support (SupportBatch41.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok37 (by rfl) (by rfl))⟩,
  ⟨11428, .positive (stress1Chunk_sound StressBatch2.ok8 11428 (by decide))⟩,
  ⟨11429, .support (SupportBatch41.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok37 (by rfl) (by rfl))⟩,
  ⟨11430, .support (SupportBatch41.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok37 (by rfl) (by rfl))⟩,
  ⟨11431, .support (SupportBatch41.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok38 (by rfl) (by rfl))⟩,
  ⟨11432, .support (SupportBatch41.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok38 (by rfl) (by rfl))⟩,
  ⟨11433, .support (SupportBatch41.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok38 (by rfl) (by rfl))⟩,
  ⟨11435, .support (SupportBatch41.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok39 (by rfl) (by rfl))⟩,
  ⟨11436, .positive (stress1Chunk_sound StressBatch2.ok8 11436 (by decide))⟩,
  ⟨11437, .support (SupportBatch41.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok39 (by rfl) (by rfl))⟩,
  ⟨11438, .support (SupportBatch41.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok39 (by rfl) (by rfl))⟩,
  ⟨11440, .support (SupportBatch41.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok39 (by rfl) (by rfl))⟩,
  ⟨11441, .support (SupportBatch41.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok40 (by rfl) (by rfl))⟩,
  ⟨11442, .support (SupportBatch41.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok40 (by rfl) (by rfl))⟩,
  ⟨11444, .support (SupportBatch41.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok40 (by rfl) (by rfl))⟩,
  ⟨11445, .support (SupportBatch41.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok40 (by rfl) (by rfl))⟩,
  ⟨11446, .support (SupportBatch41.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok41 (by rfl) (by rfl))⟩,
  ⟨11447, .support (SupportBatch41.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok41 (by rfl) (by rfl))⟩,
  ⟨11448, .support (SupportBatch41.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok41 (by rfl) (by rfl))⟩,
  ⟨11449, .support (SupportBatch41.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok41 (by rfl) (by rfl))⟩,
  ⟨11450, .support (SupportBatch41.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok42 (by rfl) (by rfl))⟩,
  ⟨11451, .support (SupportBatch41.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok42 (by rfl) (by rfl))⟩,
  ⟨11452, .support (SupportBatch41.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok42 (by rfl) (by rfl))⟩,
  ⟨11453, .support (SupportBatch41.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok42 (by rfl) (by rfl))⟩,
  ⟨11454, .support (SupportBatch41.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok43 (by rfl) (by rfl))⟩,
  ⟨11455, .support (SupportBatch41.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block192.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block192.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes192
