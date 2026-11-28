module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block18
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch6
public import LinePackings.Certificates.Cases.Order11.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes18
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨3604, .support (SupportBatch6.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨3605, .support (SupportBatch6.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨3608, .support (SupportBatch6.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨3610, .support (SupportBatch6.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨3611, .support (SupportBatch6.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨3612, .support (SupportBatch6.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok48 (by rfl) (by rfl))⟩,
  ⟨3619, .support (SupportBatch6.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨3620, .support (SupportBatch6.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨3621, .support (SupportBatch6.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨3623, .support (SupportBatch7.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨3625, .support (SupportBatch7.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨3629, .support (SupportBatch7.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨3630, .support (SupportBatch7.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨3631, .support (SupportBatch7.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨3632, .support (SupportBatch7.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨3633, .support (SupportBatch7.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨3634, .support (SupportBatch7.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨3635, .support (SupportBatch7.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨3636, .support (SupportBatch7.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨3637, .support (SupportBatch7.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨3638, .support (SupportBatch7.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨3639, .support (SupportBatch7.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨3640, .support (SupportBatch7.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨3641, .support (SupportBatch7.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨3642, .support (SupportBatch7.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨3643, .support (SupportBatch7.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨3644, .support (SupportBatch7.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨3645, .support (SupportBatch7.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨3646, .support (SupportBatch7.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨3647, .support (SupportBatch7.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨3648, .support (SupportBatch7.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨3649, .support (SupportBatch7.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨3650, .support (SupportBatch7.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨3651, .support (SupportBatch7.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨3652, .support (SupportBatch7.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨3653, .support (SupportBatch7.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨3654, .support (SupportBatch7.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨3655, .support (SupportBatch7.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨3656, .support (SupportBatch7.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨3657, .support (SupportBatch7.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨3658, .support (SupportBatch7.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨3661, .support (SupportBatch7.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨3662, .support (SupportBatch7.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨3663, .support (SupportBatch7.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨3664, .support (SupportBatch7.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨3666, .support (SupportBatch7.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨3741, .positive (stress1Chunk_sound StressBatch1.ok0 3741 (by decide))⟩,
  ⟨3742, .support (SupportBatch7.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨3744, .support (SupportBatch7.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨3745, .support (SupportBatch7.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨3746, .support (SupportBatch7.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨3747, .support (SupportBatch7.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨3749, .support (SupportBatch7.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨3750, .positive (stress1Chunk_sound StressBatch1.ok0 3750 (by decide))⟩,
  ⟨3751, .support (SupportBatch7.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨3752, .support (SupportBatch7.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨3753, .support (SupportBatch7.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨3754, .support (SupportBatch7.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨3755, .support (SupportBatch7.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨3756, .support (SupportBatch7.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨3757, .positive (stress1Chunk_sound StressBatch1.ok0 3757 (by decide))⟩,
  ⟨3758, .support (SupportBatch7.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨3759, .support (SupportBatch7.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨3760, .support (SupportBatch7.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨3761, .support (SupportBatch7.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨3762, .support (SupportBatch7.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨3763, .support (SupportBatch7.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨3764, .support (SupportBatch7.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨3765, .support (SupportBatch7.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨3768, .positive (stress1Chunk_sound StressBatch1.ok0 3768 (by decide))⟩,
  ⟨3769, .positive (stress1Chunk_sound StressBatch1.ok0 3769 (by decide))⟩,
  ⟨3770, .support (SupportBatch7.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨3771, .support (SupportBatch7.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨3772, .positive (stress1Chunk_sound StressBatch1.ok0 3772 (by decide))⟩,
  ⟨3773, .support (SupportBatch7.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨3774, .support (SupportBatch7.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨3775, .support (SupportBatch7.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨3776, .support (SupportBatch7.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨3777, .positive (stress1Chunk_sound StressBatch1.ok0 3777 (by decide))⟩,
  ⟨3778, .positive (stress1Chunk_sound StressBatch1.ok0 3778 (by decide))⟩]

theorem accepted : ∀ r ∈ Block18.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block18.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes18
