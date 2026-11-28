module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block3
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes3
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨260, .support (SupportBatch0.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok45 (by rfl) (by rfl))⟩,
  ⟨261, .support (SupportBatch0.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok46 (by rfl) (by rfl))⟩,
  ⟨262, .support (SupportBatch0.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok46 (by rfl) (by rfl))⟩,
  ⟨263, .positive (stress1Chunk_sound StressBatch0.ok3 263 (by decide))⟩,
  ⟨264, .support (SupportBatch0.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok46 (by rfl) (by rfl))⟩,
  ⟨265, .support (SupportBatch0.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok46 (by rfl) (by rfl))⟩,
  ⟨266, .support (SupportBatch0.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok47 (by rfl) (by rfl))⟩,
  ⟨267, .support (SupportBatch0.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok47 (by rfl) (by rfl))⟩,
  ⟨268, .support (SupportBatch0.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok47 (by rfl) (by rfl))⟩,
  ⟨269, .support (SupportBatch0.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok47 (by rfl) (by rfl))⟩,
  ⟨270, .positive (stress1Chunk_sound StressBatch0.ok3 270 (by decide))⟩,
  ⟨271, .support (SupportBatch0.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok48 (by rfl) (by rfl))⟩,
  ⟨272, .positive (stress1Chunk_sound StressBatch0.ok3 272 (by decide))⟩,
  ⟨273, .positive (stress1Chunk_sound StressBatch0.ok3 273 (by decide))⟩,
  ⟨274, .support (SupportBatch0.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok48 (by rfl) (by rfl))⟩,
  ⟨275, .support (SupportBatch0.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok48 (by rfl) (by rfl))⟩,
  ⟨276, .support (SupportBatch0.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok48 (by rfl) (by rfl))⟩,
  ⟨277, .support (SupportBatch0.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch0.ok49 (by rfl) (by rfl))⟩,
  ⟨278, .support (SupportBatch0.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch0.ok49 (by rfl) (by rfl))⟩,
  ⟨279, .support (SupportBatch0.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch0.ok49 (by rfl) (by rfl))⟩,
  ⟨280, .support (SupportBatch0.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch0.ok49 (by rfl) (by rfl))⟩,
  ⟨281, .support (SupportBatch1.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok0 (by rfl) (by rfl))⟩,
  ⟨282, .support (SupportBatch1.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok0 (by rfl) (by rfl))⟩,
  ⟨283, .support (SupportBatch1.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok0 (by rfl) (by rfl))⟩,
  ⟨284, .support (SupportBatch1.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok0 (by rfl) (by rfl))⟩,
  ⟨285, .support (SupportBatch1.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok1 (by rfl) (by rfl))⟩,
  ⟨286, .support (SupportBatch1.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok1 (by rfl) (by rfl))⟩,
  ⟨287, .support (SupportBatch1.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok1 (by rfl) (by rfl))⟩,
  ⟨288, .support (SupportBatch1.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok1 (by rfl) (by rfl))⟩,
  ⟨289, .support (SupportBatch1.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok2 (by rfl) (by rfl))⟩,
  ⟨290, .support (SupportBatch1.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok2 (by rfl) (by rfl))⟩,
  ⟨291, .support (SupportBatch1.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok2 (by rfl) (by rfl))⟩,
  ⟨292, .support (SupportBatch1.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok2 (by rfl) (by rfl))⟩,
  ⟨293, .support (SupportBatch1.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok3 (by rfl) (by rfl))⟩,
  ⟨294, .support (SupportBatch1.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok3 (by rfl) (by rfl))⟩,
  ⟨295, .positive (stress1Chunk_sound StressBatch0.ok3 295 (by decide))⟩,
  ⟨296, .support (SupportBatch1.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok3 (by rfl) (by rfl))⟩,
  ⟨297, .positive (stress1Chunk_sound StressBatch0.ok3 297 (by decide))⟩,
  ⟨298, .support (SupportBatch1.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok3 (by rfl) (by rfl))⟩,
  ⟨300, .positive (stress1Chunk_sound StressBatch0.ok3 300 (by decide))⟩,
  ⟨301, .support (SupportBatch1.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok4 (by rfl) (by rfl))⟩,
  ⟨302, .support (SupportBatch1.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok4 (by rfl) (by rfl))⟩,
  ⟨303, .support (SupportBatch1.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok4 (by rfl) (by rfl))⟩,
  ⟨306, .support (SupportBatch1.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok4 (by rfl) (by rfl))⟩,
  ⟨307, .support (SupportBatch1.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok5 (by rfl) (by rfl))⟩,
  ⟨308, .support (SupportBatch1.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok5 (by rfl) (by rfl))⟩,
  ⟨309, .positive (stress1Chunk_sound StressBatch0.ok3 309 (by decide))⟩,
  ⟨310, .support (SupportBatch1.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok5 (by rfl) (by rfl))⟩,
  ⟨311, .support (SupportBatch1.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok5 (by rfl) (by rfl))⟩,
  ⟨312, .support (SupportBatch1.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok6 (by rfl) (by rfl))⟩,
  ⟨313, .positive (stress1Chunk_sound StressBatch0.ok3 313 (by decide))⟩,
  ⟨316, .positive (stress1Chunk_sound StressBatch0.ok3 316 (by decide))⟩,
  ⟨317, .support (SupportBatch1.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok6 (by rfl) (by rfl))⟩,
  ⟨318, .positive (stress1Chunk_sound StressBatch0.ok3 318 (by decide))⟩,
  ⟨319, .support (SupportBatch1.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok6 (by rfl) (by rfl))⟩,
  ⟨320, .positive (stress1Chunk_sound StressBatch0.ok3 320 (by decide))⟩,
  ⟨321, .positive (stress1Chunk_sound StressBatch0.ok3 321 (by decide))⟩,
  ⟨324, .support (SupportBatch1.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok6 (by rfl) (by rfl))⟩,
  ⟨325, .positive (stress1Chunk_sound StressBatch0.ok3 325 (by decide))⟩,
  ⟨326, .positive (stress1Chunk_sound StressBatch0.ok3 326 (by decide))⟩,
  ⟨327, .support (SupportBatch1.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok7 (by rfl) (by rfl))⟩,
  ⟨328, .support (SupportBatch1.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok7 (by rfl) (by rfl))⟩,
  ⟨329, .support (SupportBatch1.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok7 (by rfl) (by rfl))⟩,
  ⟨330, .support (SupportBatch1.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok7 (by rfl) (by rfl))⟩,
  ⟨331, .support (SupportBatch1.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok8 (by rfl) (by rfl))⟩,
  ⟨333, .positive (stress1Chunk_sound StressBatch0.ok4 333 (by decide))⟩,
  ⟨334, .positive (stress1Chunk_sound StressBatch0.ok4 334 (by decide))⟩,
  ⟨335, .support (SupportBatch1.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok8 (by rfl) (by rfl))⟩,
  ⟨336, .support (SupportBatch1.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok8 (by rfl) (by rfl))⟩,
  ⟨337, .support (SupportBatch1.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok8 (by rfl) (by rfl))⟩,
  ⟨338, .support (SupportBatch1.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok9 (by rfl) (by rfl))⟩,
  ⟨339, .positive (stress1Chunk_sound StressBatch0.ok4 339 (by decide))⟩,
  ⟨340, .support (SupportBatch1.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok9 (by rfl) (by rfl))⟩,
  ⟨341, .support (SupportBatch1.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok9 (by rfl) (by rfl))⟩,
  ⟨342, .support (SupportBatch1.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok9 (by rfl) (by rfl))⟩,
  ⟨343, .support (SupportBatch1.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok10 (by rfl) (by rfl))⟩,
  ⟨344, .support (SupportBatch1.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok10 (by rfl) (by rfl))⟩,
  ⟨345, .positive (stress1Chunk_sound StressBatch0.ok4 345 (by decide))⟩,
  ⟨346, .support (SupportBatch1.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok10 (by rfl) (by rfl))⟩,
  ⟨347, .support (SupportBatch1.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok10 (by rfl) (by rfl))⟩,
  ⟨348, .support (SupportBatch1.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok11 (by rfl) (by rfl))⟩,
  ⟨349, .positive (stress1Chunk_sound StressBatch0.ok4 349 (by decide))⟩,
  ⟨350, .support (SupportBatch1.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok11 (by rfl) (by rfl))⟩,
  ⟨351, .support (SupportBatch1.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok11 (by rfl) (by rfl))⟩,
  ⟨352, .support (SupportBatch1.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block3.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block3.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes3
