module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block5
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes5
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨439, .support (SupportBatch1.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok28 (by rfl) (by rfl))⟩,
  ⟨440, .support (SupportBatch1.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok28 (by rfl) (by rfl))⟩,
  ⟨441, .support (SupportBatch1.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok28 (by rfl) (by rfl))⟩,
  ⟨442, .positive (stress1Chunk_sound StressBatch0.ok5 442 (by decide))⟩,
  ⟨443, .support (SupportBatch1.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok28 (by rfl) (by rfl))⟩,
  ⟨444, .support (SupportBatch1.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok29 (by rfl) (by rfl))⟩,
  ⟨445, .positive (stress1Chunk_sound StressBatch0.ok5 445 (by decide))⟩,
  ⟨446, .support (SupportBatch1.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok29 (by rfl) (by rfl))⟩,
  ⟨447, .support (SupportBatch1.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok29 (by rfl) (by rfl))⟩,
  ⟨448, .support (SupportBatch1.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok29 (by rfl) (by rfl))⟩,
  ⟨449, .support (SupportBatch1.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok30 (by rfl) (by rfl))⟩,
  ⟨450, .support (SupportBatch1.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok30 (by rfl) (by rfl))⟩,
  ⟨451, .support (SupportBatch1.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok30 (by rfl) (by rfl))⟩,
  ⟨452, .support (SupportBatch1.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok30 (by rfl) (by rfl))⟩,
  ⟨453, .support (SupportBatch1.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok31 (by rfl) (by rfl))⟩,
  ⟨454, .support (SupportBatch1.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok31 (by rfl) (by rfl))⟩,
  ⟨455, .support (SupportBatch1.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok31 (by rfl) (by rfl))⟩,
  ⟨456, .support (SupportBatch1.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok31 (by rfl) (by rfl))⟩,
  ⟨457, .support (SupportBatch1.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok32 (by rfl) (by rfl))⟩,
  ⟨458, .support (SupportBatch1.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok32 (by rfl) (by rfl))⟩,
  ⟨459, .support (SupportBatch1.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok32 (by rfl) (by rfl))⟩,
  ⟨460, .support (SupportBatch1.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok32 (by rfl) (by rfl))⟩,
  ⟨461, .support (SupportBatch1.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok33 (by rfl) (by rfl))⟩,
  ⟨463, .support (SupportBatch1.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok33 (by rfl) (by rfl))⟩,
  ⟨464, .support (SupportBatch1.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok33 (by rfl) (by rfl))⟩,
  ⟨465, .support (SupportBatch1.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok33 (by rfl) (by rfl))⟩,
  ⟨466, .support (SupportBatch1.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok34 (by rfl) (by rfl))⟩,
  ⟨467, .support (SupportBatch1.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok34 (by rfl) (by rfl))⟩,
  ⟨468, .support (SupportBatch1.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok34 (by rfl) (by rfl))⟩,
  ⟨469, .support (SupportBatch1.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok34 (by rfl) (by rfl))⟩,
  ⟨470, .support (SupportBatch1.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok35 (by rfl) (by rfl))⟩,
  ⟨472, .support (SupportBatch1.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok35 (by rfl) (by rfl))⟩,
  ⟨473, .support (SupportBatch1.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok35 (by rfl) (by rfl))⟩,
  ⟨474, .support (SupportBatch1.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok35 (by rfl) (by rfl))⟩,
  ⟨476, .support (SupportBatch1.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok36 (by rfl) (by rfl))⟩,
  ⟨477, .support (SupportBatch1.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok36 (by rfl) (by rfl))⟩,
  ⟨478, .support (SupportBatch1.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok36 (by rfl) (by rfl))⟩,
  ⟨479, .support (SupportBatch1.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok36 (by rfl) (by rfl))⟩,
  ⟨481, .support (SupportBatch1.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok37 (by rfl) (by rfl))⟩,
  ⟨482, .support (SupportBatch1.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok37 (by rfl) (by rfl))⟩,
  ⟨483, .support (SupportBatch1.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok37 (by rfl) (by rfl))⟩,
  ⟨484, .support (SupportBatch1.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok37 (by rfl) (by rfl))⟩,
  ⟨485, .support (SupportBatch1.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok38 (by rfl) (by rfl))⟩,
  ⟨487, .support (SupportBatch1.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok38 (by rfl) (by rfl))⟩,
  ⟨488, .support (SupportBatch1.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok38 (by rfl) (by rfl))⟩,
  ⟨490, .support (SupportBatch1.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok38 (by rfl) (by rfl))⟩,
  ⟨491, .support (SupportBatch1.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok39 (by rfl) (by rfl))⟩,
  ⟨492, .support (SupportBatch1.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok39 (by rfl) (by rfl))⟩,
  ⟨493, .support (SupportBatch1.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok39 (by rfl) (by rfl))⟩,
  ⟨494, .support (SupportBatch1.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok39 (by rfl) (by rfl))⟩,
  ⟨495, .support (SupportBatch1.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok40 (by rfl) (by rfl))⟩,
  ⟨496, .support (SupportBatch1.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok40 (by rfl) (by rfl))⟩,
  ⟨497, .support (SupportBatch1.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok40 (by rfl) (by rfl))⟩,
  ⟨498, .support (SupportBatch1.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok40 (by rfl) (by rfl))⟩,
  ⟨499, .support (SupportBatch1.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok41 (by rfl) (by rfl))⟩,
  ⟨500, .support (SupportBatch1.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok41 (by rfl) (by rfl))⟩,
  ⟨501, .support (SupportBatch1.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok41 (by rfl) (by rfl))⟩,
  ⟨502, .support (SupportBatch1.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok41 (by rfl) (by rfl))⟩,
  ⟨503, .support (SupportBatch1.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block5.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block5.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes5
