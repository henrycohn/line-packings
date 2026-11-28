module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block164
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes164
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10125, .support (SupportBatch36.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok29 (by rfl) (by rfl))⟩,
  ⟨10126, .support (SupportBatch36.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok29 (by rfl) (by rfl))⟩,
  ⟨10127, .support (SupportBatch36.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok29 (by rfl) (by rfl))⟩,
  ⟨10128, .positive (stress1Chunk_sound StressBatch2.ok6 10128 (by decide))⟩,
  ⟨10129, .support (SupportBatch36.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok30 (by rfl) (by rfl))⟩,
  ⟨10130, .support (SupportBatch36.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok30 (by rfl) (by rfl))⟩,
  ⟨10131, .support (SupportBatch36.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok30 (by rfl) (by rfl))⟩,
  ⟨10132, .positive (stress1Chunk_sound StressBatch2.ok6 10132 (by decide))⟩,
  ⟨10133, .support (SupportBatch36.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok30 (by rfl) (by rfl))⟩,
  ⟨10134, .support (SupportBatch36.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok31 (by rfl) (by rfl))⟩,
  ⟨10135, .support (SupportBatch36.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok31 (by rfl) (by rfl))⟩,
  ⟨10136, .support (SupportBatch36.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok31 (by rfl) (by rfl))⟩,
  ⟨10137, .support (SupportBatch36.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok31 (by rfl) (by rfl))⟩,
  ⟨10138, .support (SupportBatch36.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok32 (by rfl) (by rfl))⟩,
  ⟨10139, .support (SupportBatch36.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok32 (by rfl) (by rfl))⟩,
  ⟨10140, .support (SupportBatch36.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok32 (by rfl) (by rfl))⟩,
  ⟨10141, .support (SupportBatch36.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok32 (by rfl) (by rfl))⟩,
  ⟨10142, .support (SupportBatch36.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok33 (by rfl) (by rfl))⟩,
  ⟨10143, .support (SupportBatch36.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok33 (by rfl) (by rfl))⟩,
  ⟨10144, .support (SupportBatch36.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok33 (by rfl) (by rfl))⟩,
  ⟨10145, .support (SupportBatch36.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok33 (by rfl) (by rfl))⟩,
  ⟨10146, .support (SupportBatch36.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok34 (by rfl) (by rfl))⟩,
  ⟨10147, .support (SupportBatch36.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok34 (by rfl) (by rfl))⟩,
  ⟨10148, .support (SupportBatch36.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok34 (by rfl) (by rfl))⟩,
  ⟨10150, .support (SupportBatch36.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok35 (by rfl) (by rfl))⟩,
  ⟨10151, .positive (stress1Chunk_sound StressBatch2.ok6 10151 (by decide))⟩,
  ⟨10152, .support (SupportBatch36.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok35 (by rfl) (by rfl))⟩,
  ⟨10153, .support (SupportBatch36.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok35 (by rfl) (by rfl))⟩,
  ⟨10154, .positive (stress1Chunk_sound StressBatch2.ok6 10154 (by decide))⟩,
  ⟨10155, .support (SupportBatch36.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok35 (by rfl) (by rfl))⟩,
  ⟨10156, .positive (stress1Chunk_sound StressBatch2.ok6 10156 (by decide))⟩,
  ⟨10158, .support (SupportBatch36.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok36 (by rfl) (by rfl))⟩,
  ⟨10159, .support (SupportBatch36.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok36 (by rfl) (by rfl))⟩,
  ⟨10160, .support (SupportBatch36.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok36 (by rfl) (by rfl))⟩,
  ⟨10161, .support (SupportBatch36.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok36 (by rfl) (by rfl))⟩,
  ⟨10162, .support (SupportBatch36.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok37 (by rfl) (by rfl))⟩,
  ⟨10163, .support (SupportBatch36.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok37 (by rfl) (by rfl))⟩,
  ⟨10164, .support (SupportBatch36.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok37 (by rfl) (by rfl))⟩,
  ⟨10165, .support (SupportBatch36.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok37 (by rfl) (by rfl))⟩,
  ⟨10166, .support (SupportBatch36.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok38 (by rfl) (by rfl))⟩,
  ⟨10167, .support (SupportBatch36.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok38 (by rfl) (by rfl))⟩,
  ⟨10168, .support (SupportBatch36.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok38 (by rfl) (by rfl))⟩,
  ⟨10169, .support (SupportBatch36.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok38 (by rfl) (by rfl))⟩,
  ⟨10170, .support (SupportBatch36.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok39 (by rfl) (by rfl))⟩,
  ⟨10171, .positive (stress1Chunk_sound StressBatch2.ok6 10171 (by decide))⟩,
  ⟨10172, .support (SupportBatch36.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok39 (by rfl) (by rfl))⟩,
  ⟨10173, .support (SupportBatch36.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok39 (by rfl) (by rfl))⟩,
  ⟨10174, .support (SupportBatch36.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok39 (by rfl) (by rfl))⟩,
  ⟨10176, .support (SupportBatch36.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok40 (by rfl) (by rfl))⟩,
  ⟨10177, .support (SupportBatch36.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok40 (by rfl) (by rfl))⟩,
  ⟨10179, .positive (stress1Chunk_sound StressBatch2.ok6 10179 (by decide))⟩]

theorem accepted : ∀ r ∈ Block164.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block164.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes164
