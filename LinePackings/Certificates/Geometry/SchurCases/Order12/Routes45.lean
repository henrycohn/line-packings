module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block45
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch11
public import LinePackings.Certificates.Cases.Order12.SupportBatch12

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes45
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3392, .support (SupportBatch11.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok48 (by rfl) (by rfl))⟩,
  ⟨3393, .support (SupportBatch11.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok48 (by rfl) (by rfl))⟩,
  ⟨3394, .support (SupportBatch11.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok48 (by rfl) (by rfl))⟩,
  ⟨3395, .support (SupportBatch11.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok48 (by rfl) (by rfl))⟩,
  ⟨3397, .support (SupportBatch11.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok49 (by rfl) (by rfl))⟩,
  ⟨3424, .positive (stress1Chunk_sound StressBatch1.ok2 3424 (by decide))⟩,
  ⟨3425, .support (SupportBatch11.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok49 (by rfl) (by rfl))⟩,
  ⟨3426, .support (SupportBatch11.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok49 (by rfl) (by rfl))⟩,
  ⟨3428, .support (SupportBatch11.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok49 (by rfl) (by rfl))⟩,
  ⟨3432, .support (SupportBatch12.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok0 (by rfl) (by rfl))⟩,
  ⟨3434, .support (SupportBatch12.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok0 (by rfl) (by rfl))⟩,
  ⟨3436, .support (SupportBatch12.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok0 (by rfl) (by rfl))⟩,
  ⟨3440, .positive (stress1Chunk_sound StressBatch1.ok2 3440 (by decide))⟩,
  ⟨3441, .support (SupportBatch12.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok0 (by rfl) (by rfl))⟩,
  ⟨3442, .support (SupportBatch12.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok1 (by rfl) (by rfl))⟩,
  ⟨3444, .positive (stress1Chunk_sound StressBatch1.ok2 3444 (by decide))⟩,
  ⟨3446, .positive (stress1Chunk_sound StressBatch1.ok2 3446 (by decide))⟩,
  ⟨3447, .support (SupportBatch12.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok1 (by rfl) (by rfl))⟩,
  ⟨3450, .support (SupportBatch12.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok1 (by rfl) (by rfl))⟩,
  ⟨3452, .positive (stress1Chunk_sound StressBatch1.ok2 3452 (by decide))⟩,
  ⟨3453, .support (SupportBatch12.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok1 (by rfl) (by rfl))⟩,
  ⟨3454, .support (SupportBatch12.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok2 (by rfl) (by rfl))⟩,
  ⟨3456, .support (SupportBatch12.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok2 (by rfl) (by rfl))⟩,
  ⟨3457, .support (SupportBatch12.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok2 (by rfl) (by rfl))⟩,
  ⟨3458, .support (SupportBatch12.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok2 (by rfl) (by rfl))⟩,
  ⟨3463, .support (SupportBatch12.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok3 (by rfl) (by rfl))⟩,
  ⟨3464, .support (SupportBatch12.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok3 (by rfl) (by rfl))⟩,
  ⟨3467, .support (SupportBatch12.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok3 (by rfl) (by rfl))⟩,
  ⟨3469, .support (SupportBatch12.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok3 (by rfl) (by rfl))⟩,
  ⟨3471, .support (SupportBatch12.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok4 (by rfl) (by rfl))⟩,
  ⟨3472, .support (SupportBatch12.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok4 (by rfl) (by rfl))⟩,
  ⟨3473, .support (SupportBatch12.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok4 (by rfl) (by rfl))⟩,
  ⟨3474, .support (SupportBatch12.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok4 (by rfl) (by rfl))⟩,
  ⟨3475, .support (SupportBatch12.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok5 (by rfl) (by rfl))⟩,
  ⟨3476, .support (SupportBatch12.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok5 (by rfl) (by rfl))⟩,
  ⟨3477, .support (SupportBatch12.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok5 (by rfl) (by rfl))⟩,
  ⟨3478, .support (SupportBatch12.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok5 (by rfl) (by rfl))⟩,
  ⟨3479, .support (SupportBatch12.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok6 (by rfl) (by rfl))⟩,
  ⟨3480, .support (SupportBatch12.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok6 (by rfl) (by rfl))⟩,
  ⟨3481, .support (SupportBatch12.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok6 (by rfl) (by rfl))⟩,
  ⟨3482, .support (SupportBatch12.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok6 (by rfl) (by rfl))⟩,
  ⟨3483, .support (SupportBatch12.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok7 (by rfl) (by rfl))⟩,
  ⟨3484, .support (SupportBatch12.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok7 (by rfl) (by rfl))⟩,
  ⟨3485, .support (SupportBatch12.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok7 (by rfl) (by rfl))⟩,
  ⟨3486, .support (SupportBatch12.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok7 (by rfl) (by rfl))⟩,
  ⟨3488, .support (SupportBatch12.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok8 (by rfl) (by rfl))⟩,
  ⟨3489, .support (SupportBatch12.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok8 (by rfl) (by rfl))⟩,
  ⟨3490, .support (SupportBatch12.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok8 (by rfl) (by rfl))⟩,
  ⟨3491, .support (SupportBatch12.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok8 (by rfl) (by rfl))⟩,
  ⟨3492, .support (SupportBatch12.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok9 (by rfl) (by rfl))⟩,
  ⟨3493, .support (SupportBatch12.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok9 (by rfl) (by rfl))⟩,
  ⟨3495, .support (SupportBatch12.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok9 (by rfl) (by rfl))⟩,
  ⟨3496, .support (SupportBatch12.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok9 (by rfl) (by rfl))⟩,
  ⟨3497, .support (SupportBatch12.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok10 (by rfl) (by rfl))⟩,
  ⟨3498, .support (SupportBatch12.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok10 (by rfl) (by rfl))⟩,
  ⟨3499, .support (SupportBatch12.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok10 (by rfl) (by rfl))⟩,
  ⟨3501, .support (SupportBatch12.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok10 (by rfl) (by rfl))⟩,
  ⟨3502, .support (SupportBatch12.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok11 (by rfl) (by rfl))⟩,
  ⟨3503, .support (SupportBatch12.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok11 (by rfl) (by rfl))⟩,
  ⟨3504, .support (SupportBatch12.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok11 (by rfl) (by rfl))⟩,
  ⟨3506, .support (SupportBatch12.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok11 (by rfl) (by rfl))⟩,
  ⟨3510, .support (SupportBatch12.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok12 (by rfl) (by rfl))⟩,
  ⟨3511, .support (SupportBatch12.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok12 (by rfl) (by rfl))⟩,
  ⟨3512, .support (SupportBatch12.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok12 (by rfl) (by rfl))⟩,
  ⟨3514, .support (SupportBatch12.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block45.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block45.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes45
