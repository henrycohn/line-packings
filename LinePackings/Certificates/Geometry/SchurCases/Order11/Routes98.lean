module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block98
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes98
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15356, .support (SupportBatch32.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok0 (by rfl) (by rfl))⟩,
  ⟨15357, .support (SupportBatch32.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok0 (by rfl) (by rfl))⟩,
  ⟨15360, .support (SupportBatch32.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok0 (by rfl) (by rfl))⟩,
  ⟨15361, .support (SupportBatch32.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok1 (by rfl) (by rfl))⟩,
  ⟨15362, .support (SupportBatch32.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok1 (by rfl) (by rfl))⟩,
  ⟨15363, .support (SupportBatch32.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok1 (by rfl) (by rfl))⟩,
  ⟨15365, .support (SupportBatch32.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok1 (by rfl) (by rfl))⟩,
  ⟨15366, .support (SupportBatch32.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok2 (by rfl) (by rfl))⟩,
  ⟨15371, .support (SupportBatch32.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok2 (by rfl) (by rfl))⟩,
  ⟨15372, .support (SupportBatch32.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok2 (by rfl) (by rfl))⟩,
  ⟨15373, .support (SupportBatch32.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok2 (by rfl) (by rfl))⟩,
  ⟨15374, .support (SupportBatch32.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok3 (by rfl) (by rfl))⟩,
  ⟨15375, .support (SupportBatch32.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok3 (by rfl) (by rfl))⟩,
  ⟨15376, .support (SupportBatch32.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok3 (by rfl) (by rfl))⟩,
  ⟨15377, .support (SupportBatch32.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok3 (by rfl) (by rfl))⟩,
  ⟨15378, .support (SupportBatch32.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok4 (by rfl) (by rfl))⟩,
  ⟨15379, .support (SupportBatch32.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok4 (by rfl) (by rfl))⟩,
  ⟨15380, .support (SupportBatch32.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok4 (by rfl) (by rfl))⟩,
  ⟨15381, .support (SupportBatch32.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok4 (by rfl) (by rfl))⟩,
  ⟨15382, .support (SupportBatch32.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok5 (by rfl) (by rfl))⟩,
  ⟨15383, .support (SupportBatch32.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok5 (by rfl) (by rfl))⟩,
  ⟨15385, .support (SupportBatch32.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok5 (by rfl) (by rfl))⟩,
  ⟨15386, .support (SupportBatch32.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok5 (by rfl) (by rfl))⟩,
  ⟨15387, .positive (stress1Chunk_sound StressBatch2.ok4 15387 (by decide))⟩,
  ⟨15388, .support (SupportBatch32.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok6 (by rfl) (by rfl))⟩,
  ⟨15389, .support (SupportBatch32.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok6 (by rfl) (by rfl))⟩,
  ⟨15390, .support (SupportBatch32.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok6 (by rfl) (by rfl))⟩,
  ⟨15392, .support (SupportBatch32.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok6 (by rfl) (by rfl))⟩,
  ⟨15394, .support (SupportBatch32.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok7 (by rfl) (by rfl))⟩,
  ⟨15395, .support (SupportBatch32.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok7 (by rfl) (by rfl))⟩,
  ⟨15396, .support (SupportBatch32.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok7 (by rfl) (by rfl))⟩,
  ⟨15397, .support (SupportBatch32.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok7 (by rfl) (by rfl))⟩,
  ⟨15399, .support (SupportBatch32.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok8 (by rfl) (by rfl))⟩,
  ⟨15400, .support (SupportBatch32.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok8 (by rfl) (by rfl))⟩,
  ⟨15401, .support (SupportBatch32.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok8 (by rfl) (by rfl))⟩,
  ⟨15402, .support (SupportBatch32.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok8 (by rfl) (by rfl))⟩,
  ⟨15403, .support (SupportBatch32.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok9 (by rfl) (by rfl))⟩,
  ⟨15404, .support (SupportBatch32.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok9 (by rfl) (by rfl))⟩,
  ⟨15405, .support (SupportBatch32.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok9 (by rfl) (by rfl))⟩,
  ⟨15406, .support (SupportBatch32.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok9 (by rfl) (by rfl))⟩,
  ⟨15407, .support (SupportBatch32.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok10 (by rfl) (by rfl))⟩,
  ⟨15408, .support (SupportBatch32.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok10 (by rfl) (by rfl))⟩,
  ⟨15409, .support (SupportBatch32.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok10 (by rfl) (by rfl))⟩,
  ⟨15411, .support (SupportBatch32.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok10 (by rfl) (by rfl))⟩,
  ⟨15412, .support (SupportBatch32.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok11 (by rfl) (by rfl))⟩,
  ⟨15413, .support (SupportBatch32.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok11 (by rfl) (by rfl))⟩,
  ⟨15414, .support (SupportBatch32.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok11 (by rfl) (by rfl))⟩,
  ⟨15415, .support (SupportBatch32.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok11 (by rfl) (by rfl))⟩,
  ⟨15417, .support (SupportBatch32.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok12 (by rfl) (by rfl))⟩,
  ⟨15418, .support (SupportBatch32.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok12 (by rfl) (by rfl))⟩,
  ⟨15419, .support (SupportBatch32.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok12 (by rfl) (by rfl))⟩,
  ⟨15420, .support (SupportBatch32.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok12 (by rfl) (by rfl))⟩,
  ⟨15422, .support (SupportBatch32.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block98.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block98.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes98
