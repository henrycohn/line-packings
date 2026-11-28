module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block69
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch23

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes69
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11228, .support (SupportBatch23.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok0 (by rfl) (by rfl))⟩,
  ⟨11229, .support (SupportBatch23.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok0 (by rfl) (by rfl))⟩,
  ⟨11230, .support (SupportBatch23.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok0 (by rfl) (by rfl))⟩,
  ⟨11231, .support (SupportBatch23.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok0 (by rfl) (by rfl))⟩,
  ⟨11232, .support (SupportBatch23.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok1 (by rfl) (by rfl))⟩,
  ⟨11233, .support (SupportBatch23.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok1 (by rfl) (by rfl))⟩,
  ⟨11234, .support (SupportBatch23.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok1 (by rfl) (by rfl))⟩,
  ⟨11235, .support (SupportBatch23.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok1 (by rfl) (by rfl))⟩,
  ⟨11236, .support (SupportBatch23.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok2 (by rfl) (by rfl))⟩,
  ⟨11237, .support (SupportBatch23.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok2 (by rfl) (by rfl))⟩,
  ⟨11238, .support (SupportBatch23.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok2 (by rfl) (by rfl))⟩,
  ⟨11240, .support (SupportBatch23.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok3 (by rfl) (by rfl))⟩,
  ⟨11242, .support (SupportBatch23.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok3 (by rfl) (by rfl))⟩,
  ⟨11243, .support (SupportBatch23.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok3 (by rfl) (by rfl))⟩,
  ⟨11244, .positive (stress1Chunk_sound StressBatch1.ok11 11244 (by decide))⟩,
  ⟨11245, .support (SupportBatch23.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok3 (by rfl) (by rfl))⟩,
  ⟨11246, .support (SupportBatch23.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok4 (by rfl) (by rfl))⟩,
  ⟨11247, .positive (stress1Chunk_sound StressBatch1.ok11 11247 (by decide))⟩,
  ⟨11248, .support (SupportBatch23.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok4 (by rfl) (by rfl))⟩,
  ⟨11249, .support (SupportBatch23.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok4 (by rfl) (by rfl))⟩,
  ⟨11250, .support (SupportBatch23.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok4 (by rfl) (by rfl))⟩,
  ⟨11251, .support (SupportBatch23.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok5 (by rfl) (by rfl))⟩,
  ⟨11252, .support (SupportBatch23.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok5 (by rfl) (by rfl))⟩,
  ⟨11253, .support (SupportBatch23.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok5 (by rfl) (by rfl))⟩,
  ⟨11254, .support (SupportBatch23.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok5 (by rfl) (by rfl))⟩,
  ⟨11257, .support (SupportBatch23.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok6 (by rfl) (by rfl))⟩,
  ⟨11260, .support (SupportBatch23.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok6 (by rfl) (by rfl))⟩,
  ⟨11261, .support (SupportBatch23.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok7 (by rfl) (by rfl))⟩,
  ⟨11262, .support (SupportBatch23.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok7 (by rfl) (by rfl))⟩,
  ⟨11263, .positive (stress1Chunk_sound StressBatch1.ok11 11263 (by decide))⟩,
  ⟨11264, .positive (stress1Chunk_sound StressBatch1.ok11 11264 (by decide))⟩,
  ⟨11265, .support (SupportBatch23.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok7 (by rfl) (by rfl))⟩,
  ⟨11266, .support (SupportBatch23.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok7 (by rfl) (by rfl))⟩,
  ⟨11267, .support (SupportBatch23.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok8 (by rfl) (by rfl))⟩,
  ⟨11268, .positive (stress1Chunk_sound StressBatch1.ok11 11268 (by decide))⟩,
  ⟨11269, .support (SupportBatch23.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok8 (by rfl) (by rfl))⟩,
  ⟨11270, .support (SupportBatch23.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok8 (by rfl) (by rfl))⟩,
  ⟨11271, .support (SupportBatch23.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok8 (by rfl) (by rfl))⟩,
  ⟨11272, .support (SupportBatch23.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok9 (by rfl) (by rfl))⟩,
  ⟨11273, .support (SupportBatch23.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok9 (by rfl) (by rfl))⟩,
  ⟨11274, .support (SupportBatch23.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok9 (by rfl) (by rfl))⟩,
  ⟨11275, .support (SupportBatch23.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok9 (by rfl) (by rfl))⟩,
  ⟨11276, .support (SupportBatch23.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok10 (by rfl) (by rfl))⟩,
  ⟨11277, .support (SupportBatch23.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok10 (by rfl) (by rfl))⟩,
  ⟨11278, .support (SupportBatch23.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok10 (by rfl) (by rfl))⟩,
  ⟨11279, .support (SupportBatch23.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok10 (by rfl) (by rfl))⟩,
  ⟨11280, .support (SupportBatch23.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok11 (by rfl) (by rfl))⟩,
  ⟨11281, .support (SupportBatch23.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok11 (by rfl) (by rfl))⟩,
  ⟨11282, .support (SupportBatch23.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok11 (by rfl) (by rfl))⟩,
  ⟨11283, .support (SupportBatch23.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok11 (by rfl) (by rfl))⟩,
  ⟨11284, .support (SupportBatch23.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok12 (by rfl) (by rfl))⟩,
  ⟨11285, .support (SupportBatch23.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok12 (by rfl) (by rfl))⟩,
  ⟨11286, .support (SupportBatch23.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok12 (by rfl) (by rfl))⟩,
  ⟨11287, .support (SupportBatch23.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok12 (by rfl) (by rfl))⟩,
  ⟨11290, .support (SupportBatch23.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok13 (by rfl) (by rfl))⟩,
  ⟨11291, .support (SupportBatch23.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok13 (by rfl) (by rfl))⟩,
  ⟨11292, .support (SupportBatch23.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok13 (by rfl) (by rfl))⟩,
  ⟨11293, .support (SupportBatch23.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok14 (by rfl) (by rfl))⟩,
  ⟨11294, .support (SupportBatch23.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok14 (by rfl) (by rfl))⟩,
  ⟨11295, .support (SupportBatch23.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok14 (by rfl) (by rfl))⟩,
  ⟨11296, .support (SupportBatch23.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok14 (by rfl) (by rfl))⟩,
  ⟨11298, .support (SupportBatch23.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok15 (by rfl) (by rfl))⟩,
  ⟨11299, .support (SupportBatch23.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block69.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block69.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes69
