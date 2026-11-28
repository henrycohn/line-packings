module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block15
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch0
public import LinePackings.Certificates.Cases.Order11.SupportBatch5
public import LinePackings.Certificates.Cases.Order11.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes15
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨3248, .support (SupportBatch5.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨3249, .support (SupportBatch5.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨3250, .support (SupportBatch5.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨3251, .support (SupportBatch5.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨3252, .support (SupportBatch5.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨3253, .support (SupportBatch6.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨3254, .support (SupportBatch6.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨3255, .support (SupportBatch6.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨3256, .support (SupportBatch6.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨3257, .support (SupportBatch6.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨3261, .support (SupportBatch6.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨3263, .support (SupportBatch6.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨3264, .support (SupportBatch6.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨3277, .positive (stress1Chunk_sound StressBatch0.ok14 3277 (by decide))⟩,
  ⟨3283, .positive (stress1Chunk_sound StressBatch0.ok14 3283 (by decide))⟩,
  ⟨3294, .positive (stress1Chunk_sound StressBatch0.ok14 3294 (by decide))⟩,
  ⟨3298, .positive (stress1Chunk_sound StressBatch0.ok14 3298 (by decide))⟩,
  ⟨3313, .support (SupportBatch6.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨3316, .support (SupportBatch6.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨3318, .support (SupportBatch6.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨3320, .support (SupportBatch6.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨3321, .support (SupportBatch6.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨3323, .support (SupportBatch6.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨3324, .support (SupportBatch6.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨3325, .support (SupportBatch6.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨3326, .support (SupportBatch6.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨3329, .support (SupportBatch6.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨3330, .support (SupportBatch6.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨3332, .support (SupportBatch6.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨3333, .support (SupportBatch6.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨3335, .support (SupportBatch6.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨3336, .support (SupportBatch6.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨3337, .support (SupportBatch6.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨3338, .support (SupportBatch6.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨3339, .support (SupportBatch6.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨3340, .support (SupportBatch6.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨3341, .support (SupportBatch6.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨3342, .support (SupportBatch6.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨3343, .support (SupportBatch6.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨3344, .support (SupportBatch6.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨3345, .support (SupportBatch6.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨3346, .support (SupportBatch6.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨3347, .support (SupportBatch6.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨3348, .support (SupportBatch6.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨3349, .support (SupportBatch6.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨3350, .support (SupportBatch6.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨3351, .support (SupportBatch6.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨3352, .support (SupportBatch6.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨3353, .support (SupportBatch6.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨3354, .support (SupportBatch6.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨3355, .support (SupportBatch6.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨3356, .support (SupportBatch6.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨3357, .support (SupportBatch6.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨3358, .support (SupportBatch6.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨3359, .support (SupportBatch6.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨3360, .support (SupportBatch6.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨3361, .support (SupportBatch6.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨3362, .support (SupportBatch6.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨3363, .support (SupportBatch6.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨3364, .support (SupportBatch6.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨3366, .support (SupportBatch6.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨3370, .support (SupportBatch6.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block15.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block15.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes15
