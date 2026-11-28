module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block57
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch19

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes57
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10247, .support (SupportBatch19.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok23 (by rfl) (by rfl))⟩,
  ⟨10248, .support (SupportBatch19.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok23 (by rfl) (by rfl))⟩,
  ⟨10250, .positive (stress1Chunk_sound StressBatch1.ok9 10250 (by decide))⟩,
  ⟨10251, .positive (stress1Chunk_sound StressBatch1.ok9 10251 (by decide))⟩,
  ⟨10252, .support (SupportBatch19.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok24 (by rfl) (by rfl))⟩,
  ⟨10253, .support (SupportBatch19.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok24 (by rfl) (by rfl))⟩,
  ⟨10254, .support (SupportBatch19.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok24 (by rfl) (by rfl))⟩,
  ⟨10255, .support (SupportBatch19.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok24 (by rfl) (by rfl))⟩,
  ⟨10256, .support (SupportBatch19.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok25 (by rfl) (by rfl))⟩,
  ⟨10257, .support (SupportBatch19.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok25 (by rfl) (by rfl))⟩,
  ⟨10258, .support (SupportBatch19.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok25 (by rfl) (by rfl))⟩,
  ⟨10259, .support (SupportBatch19.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok25 (by rfl) (by rfl))⟩,
  ⟨10260, .support (SupportBatch19.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok26 (by rfl) (by rfl))⟩,
  ⟨10261, .support (SupportBatch19.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok26 (by rfl) (by rfl))⟩,
  ⟨10262, .support (SupportBatch19.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok26 (by rfl) (by rfl))⟩,
  ⟨10263, .support (SupportBatch19.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok26 (by rfl) (by rfl))⟩,
  ⟨10266, .support (SupportBatch19.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok27 (by rfl) (by rfl))⟩,
  ⟨10267, .support (SupportBatch19.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok27 (by rfl) (by rfl))⟩,
  ⟨10268, .positive (stress1Chunk_sound StressBatch1.ok9 10268 (by decide))⟩,
  ⟨10269, .support (SupportBatch19.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok27 (by rfl) (by rfl))⟩,
  ⟨10270, .support (SupportBatch19.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok28 (by rfl) (by rfl))⟩,
  ⟨10271, .support (SupportBatch19.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok28 (by rfl) (by rfl))⟩,
  ⟨10272, .support (SupportBatch19.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok28 (by rfl) (by rfl))⟩,
  ⟨10274, .support (SupportBatch19.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok28 (by rfl) (by rfl))⟩,
  ⟨10275, .support (SupportBatch19.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok29 (by rfl) (by rfl))⟩,
  ⟨10276, .support (SupportBatch19.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok29 (by rfl) (by rfl))⟩,
  ⟨10277, .support (SupportBatch19.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok29 (by rfl) (by rfl))⟩,
  ⟨10278, .support (SupportBatch19.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok29 (by rfl) (by rfl))⟩,
  ⟨10279, .support (SupportBatch19.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok30 (by rfl) (by rfl))⟩,
  ⟨10280, .support (SupportBatch19.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok30 (by rfl) (by rfl))⟩,
  ⟨10281, .support (SupportBatch19.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok30 (by rfl) (by rfl))⟩,
  ⟨10282, .support (SupportBatch19.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok30 (by rfl) (by rfl))⟩,
  ⟨10283, .support (SupportBatch19.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok31 (by rfl) (by rfl))⟩,
  ⟨10284, .support (SupportBatch19.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok31 (by rfl) (by rfl))⟩,
  ⟨10285, .support (SupportBatch19.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok31 (by rfl) (by rfl))⟩,
  ⟨10286, .support (SupportBatch19.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok31 (by rfl) (by rfl))⟩,
  ⟨10287, .positive (stress1Chunk_sound StressBatch1.ok9 10287 (by decide))⟩,
  ⟨10288, .support (SupportBatch19.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok32 (by rfl) (by rfl))⟩,
  ⟨10289, .support (SupportBatch19.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok32 (by rfl) (by rfl))⟩,
  ⟨10290, .positive (stress1Chunk_sound StressBatch1.ok9 10290 (by decide))⟩,
  ⟨10291, .support (SupportBatch19.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok32 (by rfl) (by rfl))⟩,
  ⟨10292, .support (SupportBatch19.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok32 (by rfl) (by rfl))⟩,
  ⟨10293, .support (SupportBatch19.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok33 (by rfl) (by rfl))⟩,
  ⟨10294, .support (SupportBatch19.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok33 (by rfl) (by rfl))⟩,
  ⟨10295, .support (SupportBatch19.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok33 (by rfl) (by rfl))⟩,
  ⟨10297, .support (SupportBatch19.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok33 (by rfl) (by rfl))⟩,
  ⟨10298, .support (SupportBatch19.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok34 (by rfl) (by rfl))⟩,
  ⟨10301, .support (SupportBatch19.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok34 (by rfl) (by rfl))⟩,
  ⟨10303, .support (SupportBatch19.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok34 (by rfl) (by rfl))⟩,
  ⟨10304, .support (SupportBatch19.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok35 (by rfl) (by rfl))⟩,
  ⟨10309, .support (SupportBatch19.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok35 (by rfl) (by rfl))⟩,
  ⟨10310, .support (SupportBatch19.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok35 (by rfl) (by rfl))⟩,
  ⟨10312, .support (SupportBatch19.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok36 (by rfl) (by rfl))⟩,
  ⟨10313, .support (SupportBatch19.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok36 (by rfl) (by rfl))⟩,
  ⟨10316, .support (SupportBatch19.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok36 (by rfl) (by rfl))⟩,
  ⟨10317, .support (SupportBatch19.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok37 (by rfl) (by rfl))⟩,
  ⟨10319, .support (SupportBatch19.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok37 (by rfl) (by rfl))⟩,
  ⟨10320, .support (SupportBatch19.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok37 (by rfl) (by rfl))⟩,
  ⟨10321, .support (SupportBatch19.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok37 (by rfl) (by rfl))⟩,
  ⟨10322, .support (SupportBatch19.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block57.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block57.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes57
