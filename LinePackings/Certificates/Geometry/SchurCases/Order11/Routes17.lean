module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block17
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch0
public import LinePackings.Certificates.Cases.Order11.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes17
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨3439, .support (SupportBatch6.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨3441, .support (SupportBatch6.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨3442, .support (SupportBatch6.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨3443, .support (SupportBatch6.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨3445, .support (SupportBatch6.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨3446, .support (SupportBatch6.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨3447, .support (SupportBatch6.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨3448, .support (SupportBatch6.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨3469, .support (SupportBatch6.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨3471, .support (SupportBatch6.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨3473, .support (SupportBatch6.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨3474, .support (SupportBatch6.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨3475, .support (SupportBatch6.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨3485, .positive (stress1Chunk_sound StressBatch0.ok14 3485 (by decide))⟩,
  ⟨3486, .support (SupportBatch6.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨3487, .support (SupportBatch6.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨3488, .support (SupportBatch6.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨3489, .support (SupportBatch6.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨3490, .support (SupportBatch6.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨3491, .positive (stress1Chunk_sound StressBatch0.ok14 3491 (by decide))⟩,
  ⟨3496, .support (SupportBatch6.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨3497, .support (SupportBatch6.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨3498, .positive (stress1Chunk_sound StressBatch0.ok14 3498 (by decide))⟩,
  ⟨3499, .support (SupportBatch6.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨3500, .support (SupportBatch6.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨3507, .support (SupportBatch6.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨3509, .support (SupportBatch6.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨3511, .support (SupportBatch6.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨3515, .support (SupportBatch6.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨3517, .support (SupportBatch6.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨3519, .support (SupportBatch6.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨3520, .support (SupportBatch6.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨3521, .support (SupportBatch6.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨3522, .support (SupportBatch6.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨3523, .support (SupportBatch6.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨3524, .support (SupportBatch6.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨3527, .support (SupportBatch6.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨3529, .support (SupportBatch6.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨3534, .positive (stress1Chunk_sound StressBatch0.ok14 3534 (by decide))⟩,
  ⟨3540, .positive (stress1Chunk_sound StressBatch0.ok14 3540 (by decide))⟩,
  ⟨3541, .support (SupportBatch6.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨3542, .support (SupportBatch6.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨3543, .support (SupportBatch6.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨3544, .support (SupportBatch6.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨3545, .support (SupportBatch6.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨3546, .support (SupportBatch6.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨3549, .support (SupportBatch6.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨3550, .support (SupportBatch6.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨3553, .positive (stress1Chunk_sound StressBatch0.ok14 3553 (by decide))⟩,
  ⟨3555, .support (SupportBatch6.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨3556, .support (SupportBatch6.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨3557, .support (SupportBatch6.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨3558, .support (SupportBatch6.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨3561, .support (SupportBatch6.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨3564, .positive (stress1Chunk_sound StressBatch0.ok14 3564 (by decide))⟩,
  ⟨3567, .positive (stress1Chunk_sound StressBatch0.ok14 3567 (by decide))⟩,
  ⟨3574, .positive (stress1Chunk_sound StressBatch0.ok14 3574 (by decide))⟩,
  ⟨3576, .positive (stress1Chunk_sound StressBatch0.ok14 3576 (by decide))⟩,
  ⟨3577, .support (SupportBatch6.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨3578, .support (SupportBatch6.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨3579, .support (SupportBatch6.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨3580, .support (SupportBatch6.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨3581, .support (SupportBatch6.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨3584, .support (SupportBatch6.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨3585, .support (SupportBatch6.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨3587, .support (SupportBatch6.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨3588, .support (SupportBatch6.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨3590, .support (SupportBatch6.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨3591, .support (SupportBatch6.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨3592, .support (SupportBatch6.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨3593, .support (SupportBatch6.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨3594, .support (SupportBatch6.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨3595, .support (SupportBatch6.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨3600, .support (SupportBatch6.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨3601, .support (SupportBatch6.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨3602, .support (SupportBatch6.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block17.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block17.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes17
