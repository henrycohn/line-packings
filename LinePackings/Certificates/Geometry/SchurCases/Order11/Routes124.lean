module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block124
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes124
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17241, .positive (stress1Chunk_sound StressBatch2.ok5 17241 (by decide))⟩,
  ⟨17242, .support (SupportBatch38.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok24 (by rfl) (by rfl))⟩,
  ⟨17243, .support (SupportBatch38.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok24 (by rfl) (by rfl))⟩,
  ⟨17244, .support (SupportBatch38.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok25 (by rfl) (by rfl))⟩,
  ⟨17245, .positive (stress1Chunk_sound StressBatch2.ok5 17245 (by decide))⟩,
  ⟨17246, .support (SupportBatch38.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok25 (by rfl) (by rfl))⟩,
  ⟨17247, .support (SupportBatch38.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok25 (by rfl) (by rfl))⟩,
  ⟨17248, .support (SupportBatch38.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok25 (by rfl) (by rfl))⟩,
  ⟨17249, .support (SupportBatch38.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok26 (by rfl) (by rfl))⟩,
  ⟨17252, .support (SupportBatch38.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok26 (by rfl) (by rfl))⟩,
  ⟨17255, .support (SupportBatch38.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok27 (by rfl) (by rfl))⟩,
  ⟨17256, .support (SupportBatch38.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok27 (by rfl) (by rfl))⟩,
  ⟨17257, .support (SupportBatch38.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok27 (by rfl) (by rfl))⟩,
  ⟨17258, .support (SupportBatch38.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok28 (by rfl) (by rfl))⟩,
  ⟨17259, .support (SupportBatch38.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok28 (by rfl) (by rfl))⟩,
  ⟨17260, .support (SupportBatch38.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok28 (by rfl) (by rfl))⟩,
  ⟨17261, .support (SupportBatch38.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok28 (by rfl) (by rfl))⟩,
  ⟨17262, .support (SupportBatch38.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok29 (by rfl) (by rfl))⟩,
  ⟨17263, .support (SupportBatch38.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok29 (by rfl) (by rfl))⟩,
  ⟨17264, .support (SupportBatch38.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok29 (by rfl) (by rfl))⟩,
  ⟨17265, .support (SupportBatch38.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok29 (by rfl) (by rfl))⟩,
  ⟨17266, .support (SupportBatch38.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok30 (by rfl) (by rfl))⟩,
  ⟨17267, .support (SupportBatch38.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok30 (by rfl) (by rfl))⟩,
  ⟨17268, .support (SupportBatch38.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok30 (by rfl) (by rfl))⟩,
  ⟨17269, .support (SupportBatch38.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok30 (by rfl) (by rfl))⟩,
  ⟨17270, .support (SupportBatch38.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok31 (by rfl) (by rfl))⟩,
  ⟨17271, .support (SupportBatch38.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok31 (by rfl) (by rfl))⟩,
  ⟨17272, .support (SupportBatch38.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok31 (by rfl) (by rfl))⟩,
  ⟨17273, .support (SupportBatch38.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok31 (by rfl) (by rfl))⟩,
  ⟨17274, .support (SupportBatch38.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok32 (by rfl) (by rfl))⟩,
  ⟨17275, .support (SupportBatch38.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok32 (by rfl) (by rfl))⟩,
  ⟨17276, .support (SupportBatch38.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok32 (by rfl) (by rfl))⟩,
  ⟨17277, .support (SupportBatch38.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok32 (by rfl) (by rfl))⟩,
  ⟨17278, .support (SupportBatch38.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok33 (by rfl) (by rfl))⟩,
  ⟨17279, .support (SupportBatch38.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok33 (by rfl) (by rfl))⟩,
  ⟨17280, .support (SupportBatch38.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok33 (by rfl) (by rfl))⟩,
  ⟨17281, .support (SupportBatch38.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok33 (by rfl) (by rfl))⟩,
  ⟨17282, .support (SupportBatch38.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok34 (by rfl) (by rfl))⟩,
  ⟨17283, .support (SupportBatch38.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok34 (by rfl) (by rfl))⟩,
  ⟨17284, .support (SupportBatch38.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok34 (by rfl) (by rfl))⟩,
  ⟨17286, .support (SupportBatch38.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok34 (by rfl) (by rfl))⟩,
  ⟨17287, .support (SupportBatch38.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok35 (by rfl) (by rfl))⟩,
  ⟨17288, .support (SupportBatch38.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok35 (by rfl) (by rfl))⟩,
  ⟨17289, .support (SupportBatch38.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok35 (by rfl) (by rfl))⟩,
  ⟨17290, .support (SupportBatch38.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok35 (by rfl) (by rfl))⟩,
  ⟨17291, .support (SupportBatch38.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok36 (by rfl) (by rfl))⟩,
  ⟨17293, .support (SupportBatch38.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok36 (by rfl) (by rfl))⟩,
  ⟨17294, .support (SupportBatch38.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok36 (by rfl) (by rfl))⟩,
  ⟨17295, .support (SupportBatch38.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok36 (by rfl) (by rfl))⟩,
  ⟨17296, .support (SupportBatch38.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok37 (by rfl) (by rfl))⟩,
  ⟨17297, .support (SupportBatch38.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok37 (by rfl) (by rfl))⟩,
  ⟨17298, .support (SupportBatch38.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok37 (by rfl) (by rfl))⟩,
  ⟨17299, .support (SupportBatch38.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok37 (by rfl) (by rfl))⟩,
  ⟨17301, .support (SupportBatch38.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok38 (by rfl) (by rfl))⟩,
  ⟨17302, .support (SupportBatch38.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok38 (by rfl) (by rfl))⟩,
  ⟨17303, .support (SupportBatch38.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok38 (by rfl) (by rfl))⟩,
  ⟨17304, .support (SupportBatch38.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block124.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block124.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes124
