module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block168
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes168
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10280, .support (SupportBatch37.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok11 (by rfl) (by rfl))⟩,
  ⟨10281, .support (SupportBatch37.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok12 (by rfl) (by rfl))⟩,
  ⟨10282, .support (SupportBatch37.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok12 (by rfl) (by rfl))⟩,
  ⟨10283, .support (SupportBatch37.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok12 (by rfl) (by rfl))⟩,
  ⟨10284, .support (SupportBatch37.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok12 (by rfl) (by rfl))⟩,
  ⟨10285, .support (SupportBatch37.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok13 (by rfl) (by rfl))⟩,
  ⟨10286, .support (SupportBatch37.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok13 (by rfl) (by rfl))⟩,
  ⟨10287, .support (SupportBatch37.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok13 (by rfl) (by rfl))⟩,
  ⟨10288, .support (SupportBatch37.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok13 (by rfl) (by rfl))⟩,
  ⟨10289, .support (SupportBatch37.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok14 (by rfl) (by rfl))⟩,
  ⟨10290, .support (SupportBatch37.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok14 (by rfl) (by rfl))⟩,
  ⟨10292, .support (SupportBatch37.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok14 (by rfl) (by rfl))⟩,
  ⟨10293, .support (SupportBatch37.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok14 (by rfl) (by rfl))⟩,
  ⟨10294, .support (SupportBatch37.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok15 (by rfl) (by rfl))⟩,
  ⟨10295, .support (SupportBatch37.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok15 (by rfl) (by rfl))⟩,
  ⟨10296, .support (SupportBatch37.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok15 (by rfl) (by rfl))⟩,
  ⟨10297, .support (SupportBatch37.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok15 (by rfl) (by rfl))⟩,
  ⟨10298, .support (SupportBatch37.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok16 (by rfl) (by rfl))⟩,
  ⟨10299, .positive (stress1Chunk_sound StressBatch2.ok7 10299 (by decide))⟩,
  ⟨10300, .support (SupportBatch37.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok16 (by rfl) (by rfl))⟩,
  ⟨10301, .support (SupportBatch37.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok16 (by rfl) (by rfl))⟩,
  ⟨10302, .support (SupportBatch37.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok16 (by rfl) (by rfl))⟩,
  ⟨10303, .support (SupportBatch37.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok17 (by rfl) (by rfl))⟩,
  ⟨10304, .support (SupportBatch37.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok17 (by rfl) (by rfl))⟩,
  ⟨10305, .support (SupportBatch37.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok17 (by rfl) (by rfl))⟩,
  ⟨10306, .support (SupportBatch37.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok17 (by rfl) (by rfl))⟩,
  ⟨10307, .support (SupportBatch37.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok18 (by rfl) (by rfl))⟩,
  ⟨10308, .support (SupportBatch37.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok18 (by rfl) (by rfl))⟩,
  ⟨10309, .support (SupportBatch37.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok18 (by rfl) (by rfl))⟩,
  ⟨10310, .support (SupportBatch37.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok18 (by rfl) (by rfl))⟩,
  ⟨10312, .positive (stress1Chunk_sound StressBatch2.ok7 10312 (by decide))⟩,
  ⟨10313, .support (SupportBatch37.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok19 (by rfl) (by rfl))⟩,
  ⟨10314, .support (SupportBatch37.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok19 (by rfl) (by rfl))⟩,
  ⟨10315, .support (SupportBatch37.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok19 (by rfl) (by rfl))⟩,
  ⟨10316, .support (SupportBatch37.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block168.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block168.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes168
