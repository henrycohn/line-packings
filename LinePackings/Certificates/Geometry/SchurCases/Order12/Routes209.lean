module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block209
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes209
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12229, .support (SupportBatch45.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok6 (by rfl) (by rfl))⟩,
  ⟨12230, .support (SupportBatch45.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok7 (by rfl) (by rfl))⟩,
  ⟨12232, .support (SupportBatch45.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok7 (by rfl) (by rfl))⟩,
  ⟨12233, .support (SupportBatch45.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok7 (by rfl) (by rfl))⟩,
  ⟨12234, .support (SupportBatch45.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok7 (by rfl) (by rfl))⟩,
  ⟨12235, .support (SupportBatch45.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok8 (by rfl) (by rfl))⟩,
  ⟨12236, .support (SupportBatch45.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok8 (by rfl) (by rfl))⟩,
  ⟨12237, .support (SupportBatch45.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok8 (by rfl) (by rfl))⟩,
  ⟨12239, .support (SupportBatch45.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok8 (by rfl) (by rfl))⟩,
  ⟨12240, .support (SupportBatch45.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok9 (by rfl) (by rfl))⟩,
  ⟨12241, .support (SupportBatch45.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok9 (by rfl) (by rfl))⟩,
  ⟨12243, .support (SupportBatch45.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok9 (by rfl) (by rfl))⟩,
  ⟨12244, .support (SupportBatch45.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok9 (by rfl) (by rfl))⟩,
  ⟨12245, .support (SupportBatch45.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok10 (by rfl) (by rfl))⟩,
  ⟨12246, .support (SupportBatch45.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok10 (by rfl) (by rfl))⟩,
  ⟨12247, .support (SupportBatch45.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok10 (by rfl) (by rfl))⟩,
  ⟨12248, .support (SupportBatch45.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok10 (by rfl) (by rfl))⟩,
  ⟨12249, .support (SupportBatch45.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok11 (by rfl) (by rfl))⟩,
  ⟨12250, .support (SupportBatch45.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok11 (by rfl) (by rfl))⟩,
  ⟨12251, .support (SupportBatch45.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok11 (by rfl) (by rfl))⟩,
  ⟨12252, .support (SupportBatch45.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok11 (by rfl) (by rfl))⟩,
  ⟨12253, .support (SupportBatch45.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok12 (by rfl) (by rfl))⟩,
  ⟨12254, .support (SupportBatch45.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok12 (by rfl) (by rfl))⟩,
  ⟨12255, .positive (stress1Chunk_sound StressBatch2.ok11 12255 (by decide))⟩,
  ⟨12256, .support (SupportBatch45.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok12 (by rfl) (by rfl))⟩,
  ⟨12257, .support (SupportBatch45.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok12 (by rfl) (by rfl))⟩,
  ⟨12258, .support (SupportBatch45.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok13 (by rfl) (by rfl))⟩,
  ⟨12259, .support (SupportBatch45.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok13 (by rfl) (by rfl))⟩,
  ⟨12260, .support (SupportBatch45.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok13 (by rfl) (by rfl))⟩,
  ⟨12261, .support (SupportBatch45.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok13 (by rfl) (by rfl))⟩,
  ⟨12262, .support (SupportBatch45.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok14 (by rfl) (by rfl))⟩,
  ⟨12273, .support (SupportBatch45.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok16 (by rfl) (by rfl))⟩,
  ⟨12274, .support (SupportBatch45.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok16 (by rfl) (by rfl))⟩,
  ⟨12275, .support (SupportBatch45.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok16 (by rfl) (by rfl))⟩,
  ⟨12276, .support (SupportBatch45.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok17 (by rfl) (by rfl))⟩,
  ⟨12277, .support (SupportBatch45.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok17 (by rfl) (by rfl))⟩,
  ⟨12278, .support (SupportBatch45.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok17 (by rfl) (by rfl))⟩,
  ⟨12279, .support (SupportBatch45.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok17 (by rfl) (by rfl))⟩,
  ⟨12280, .support (SupportBatch45.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block209.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block209.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes209
