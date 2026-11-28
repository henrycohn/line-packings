module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block109
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch26

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes109
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7337, .support (SupportBatch26.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok7 (by rfl) (by rfl))⟩,
  ⟨7338, .support (SupportBatch26.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok7 (by rfl) (by rfl))⟩,
  ⟨7341, .support (SupportBatch26.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok7 (by rfl) (by rfl))⟩,
  ⟨7342, .support (SupportBatch26.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok8 (by rfl) (by rfl))⟩,
  ⟨7343, .support (SupportBatch26.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok8 (by rfl) (by rfl))⟩,
  ⟨7344, .positive (stress1Chunk_sound StressBatch1.ok13 7344 (by decide))⟩,
  ⟨7346, .support (SupportBatch26.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok8 (by rfl) (by rfl))⟩,
  ⟨7347, .positive (stress1Chunk_sound StressBatch1.ok13 7347 (by decide))⟩,
  ⟨7348, .support (SupportBatch26.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok8 (by rfl) (by rfl))⟩,
  ⟨7349, .support (SupportBatch26.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok9 (by rfl) (by rfl))⟩,
  ⟨7350, .support (SupportBatch26.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok9 (by rfl) (by rfl))⟩,
  ⟨7351, .support (SupportBatch26.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok9 (by rfl) (by rfl))⟩,
  ⟨7352, .support (SupportBatch26.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok9 (by rfl) (by rfl))⟩,
  ⟨7354, .support (SupportBatch26.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok10 (by rfl) (by rfl))⟩,
  ⟨7355, .support (SupportBatch26.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok10 (by rfl) (by rfl))⟩,
  ⟨7356, .support (SupportBatch26.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok10 (by rfl) (by rfl))⟩,
  ⟨7357, .support (SupportBatch26.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok10 (by rfl) (by rfl))⟩,
  ⟨7358, .support (SupportBatch26.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok11 (by rfl) (by rfl))⟩,
  ⟨7359, .support (SupportBatch26.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok11 (by rfl) (by rfl))⟩,
  ⟨7360, .support (SupportBatch26.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok11 (by rfl) (by rfl))⟩,
  ⟨7361, .support (SupportBatch26.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok11 (by rfl) (by rfl))⟩,
  ⟨7362, .support (SupportBatch26.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok12 (by rfl) (by rfl))⟩,
  ⟨7363, .support (SupportBatch26.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok12 (by rfl) (by rfl))⟩,
  ⟨7364, .support (SupportBatch26.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok12 (by rfl) (by rfl))⟩,
  ⟨7367, .support (SupportBatch26.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok12 (by rfl) (by rfl))⟩,
  ⟨7369, .support (SupportBatch26.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok13 (by rfl) (by rfl))⟩,
  ⟨7370, .support (SupportBatch26.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok13 (by rfl) (by rfl))⟩,
  ⟨7371, .support (SupportBatch26.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok13 (by rfl) (by rfl))⟩,
  ⟨7372, .support (SupportBatch26.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok13 (by rfl) (by rfl))⟩,
  ⟨7374, .support (SupportBatch26.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok14 (by rfl) (by rfl))⟩,
  ⟨7375, .support (SupportBatch26.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok14 (by rfl) (by rfl))⟩,
  ⟨7376, .support (SupportBatch26.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok14 (by rfl) (by rfl))⟩,
  ⟨7377, .support (SupportBatch26.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok14 (by rfl) (by rfl))⟩,
  ⟨7378, .positive (stress1Chunk_sound StressBatch1.ok13 7378 (by decide))⟩,
  ⟨7379, .support (SupportBatch26.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok15 (by rfl) (by rfl))⟩,
  ⟨7380, .support (SupportBatch26.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok15 (by rfl) (by rfl))⟩,
  ⟨7381, .support (SupportBatch26.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok15 (by rfl) (by rfl))⟩,
  ⟨7382, .support (SupportBatch26.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok15 (by rfl) (by rfl))⟩,
  ⟨7383, .support (SupportBatch26.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok16 (by rfl) (by rfl))⟩,
  ⟨7384, .support (SupportBatch26.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok16 (by rfl) (by rfl))⟩,
  ⟨7385, .support (SupportBatch26.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok16 (by rfl) (by rfl))⟩,
  ⟨7386, .support (SupportBatch26.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok16 (by rfl) (by rfl))⟩,
  ⟨7387, .support (SupportBatch26.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok17 (by rfl) (by rfl))⟩,
  ⟨7389, .support (SupportBatch26.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok17 (by rfl) (by rfl))⟩,
  ⟨7390, .support (SupportBatch26.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok17 (by rfl) (by rfl))⟩,
  ⟨7391, .support (SupportBatch26.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok17 (by rfl) (by rfl))⟩,
  ⟨7392, .support (SupportBatch26.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok18 (by rfl) (by rfl))⟩,
  ⟨7393, .support (SupportBatch26.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok18 (by rfl) (by rfl))⟩,
  ⟨7394, .support (SupportBatch26.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block109.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block109.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes109
