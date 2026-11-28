module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block116
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch27
public import LinePackings.Certificates.Cases.Order12.SupportBatch28

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes116
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7829, .support (SupportBatch27.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok39 (by rfl) (by rfl))⟩,
  ⟨7830, .positive (stress1Chunk_sound StressBatch1.ok14 7830 (by decide))⟩,
  ⟨7831, .positive (stress1Chunk_sound StressBatch1.ok14 7831 (by decide))⟩,
  ⟨7832, .positive (stress1Chunk_sound StressBatch1.ok14 7832 (by decide))⟩,
  ⟨7833, .positive (stress1Chunk_sound StressBatch1.ok14 7833 (by decide))⟩,
  ⟨7834, .support (SupportBatch27.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok39 (by rfl) (by rfl))⟩,
  ⟨7835, .support (SupportBatch27.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok39 (by rfl) (by rfl))⟩,
  ⟨7836, .support (SupportBatch27.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok39 (by rfl) (by rfl))⟩,
  ⟨7837, .support (SupportBatch27.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok40 (by rfl) (by rfl))⟩,
  ⟨7838, .support (SupportBatch27.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok40 (by rfl) (by rfl))⟩,
  ⟨7839, .support (SupportBatch27.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok40 (by rfl) (by rfl))⟩,
  ⟨7840, .support (SupportBatch27.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok40 (by rfl) (by rfl))⟩,
  ⟨7841, .support (SupportBatch27.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok41 (by rfl) (by rfl))⟩,
  ⟨7842, .positive (stress1Chunk_sound StressBatch1.ok14 7842 (by decide))⟩,
  ⟨7843, .positive (stress1Chunk_sound StressBatch1.ok14 7843 (by decide))⟩,
  ⟨7844, .positive (stress1Chunk_sound StressBatch1.ok14 7844 (by decide))⟩,
  ⟨7845, .support (SupportBatch27.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok41 (by rfl) (by rfl))⟩,
  ⟨7846, .positive (stress1Chunk_sound StressBatch1.ok14 7846 (by decide))⟩,
  ⟨7847, .positive (stress1Chunk_sound StressBatch1.ok14 7847 (by decide))⟩,
  ⟨7848, .support (SupportBatch27.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok41 (by rfl) (by rfl))⟩,
  ⟨7849, .support (SupportBatch27.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok41 (by rfl) (by rfl))⟩,
  ⟨7850, .support (SupportBatch27.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok42 (by rfl) (by rfl))⟩,
  ⟨7851, .support (SupportBatch27.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok42 (by rfl) (by rfl))⟩,
  ⟨7852, .support (SupportBatch27.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok42 (by rfl) (by rfl))⟩,
  ⟨7853, .support (SupportBatch27.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok42 (by rfl) (by rfl))⟩,
  ⟨7854, .support (SupportBatch27.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok43 (by rfl) (by rfl))⟩,
  ⟨7855, .support (SupportBatch27.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok43 (by rfl) (by rfl))⟩,
  ⟨7856, .support (SupportBatch27.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok43 (by rfl) (by rfl))⟩,
  ⟨7857, .support (SupportBatch27.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok43 (by rfl) (by rfl))⟩,
  ⟨7858, .support (SupportBatch27.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok44 (by rfl) (by rfl))⟩,
  ⟨7861, .support (SupportBatch27.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok44 (by rfl) (by rfl))⟩,
  ⟨7862, .positive (stress1Chunk_sound StressBatch1.ok14 7862 (by decide))⟩,
  ⟨7863, .support (SupportBatch27.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok44 (by rfl) (by rfl))⟩,
  ⟨7864, .support (SupportBatch27.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok44 (by rfl) (by rfl))⟩,
  ⟨7865, .support (SupportBatch27.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok45 (by rfl) (by rfl))⟩,
  ⟨7867, .support (SupportBatch27.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok45 (by rfl) (by rfl))⟩,
  ⟨7868, .positive (stress1Chunk_sound StressBatch1.ok14 7868 (by decide))⟩,
  ⟨7869, .support (SupportBatch27.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok45 (by rfl) (by rfl))⟩,
  ⟨7870, .positive (stress1Chunk_sound StressBatch1.ok14 7870 (by decide))⟩,
  ⟨7871, .support (SupportBatch27.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok45 (by rfl) (by rfl))⟩,
  ⟨7872, .support (SupportBatch27.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok46 (by rfl) (by rfl))⟩,
  ⟨7873, .support (SupportBatch27.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok46 (by rfl) (by rfl))⟩,
  ⟨7874, .positive (stress1Chunk_sound StressBatch1.ok14 7874 (by decide))⟩,
  ⟨7875, .support (SupportBatch27.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok46 (by rfl) (by rfl))⟩,
  ⟨7876, .support (SupportBatch27.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok46 (by rfl) (by rfl))⟩,
  ⟨7877, .positive (stress1Chunk_sound StressBatch1.ok14 7877 (by decide))⟩,
  ⟨7878, .support (SupportBatch27.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok47 (by rfl) (by rfl))⟩,
  ⟨7879, .positive (stress1Chunk_sound StressBatch1.ok14 7879 (by decide))⟩,
  ⟨7880, .support (SupportBatch27.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok47 (by rfl) (by rfl))⟩,
  ⟨7881, .support (SupportBatch27.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok47 (by rfl) (by rfl))⟩,
  ⟨7882, .positive (stress1Chunk_sound StressBatch1.ok14 7882 (by decide))⟩,
  ⟨7883, .support (SupportBatch27.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok47 (by rfl) (by rfl))⟩,
  ⟨7884, .support (SupportBatch27.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok48 (by rfl) (by rfl))⟩,
  ⟨7885, .positive (stress1Chunk_sound StressBatch1.ok14 7885 (by decide))⟩,
  ⟨7886, .positive (stress1Chunk_sound StressBatch2.ok0 7886 (by decide))⟩,
  ⟨7887, .positive (stress1Chunk_sound StressBatch2.ok0 7887 (by decide))⟩,
  ⟨7888, .support (SupportBatch27.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok48 (by rfl) (by rfl))⟩,
  ⟨7890, .support (SupportBatch27.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok48 (by rfl) (by rfl))⟩,
  ⟨7891, .support (SupportBatch27.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok48 (by rfl) (by rfl))⟩,
  ⟨7892, .positive (stress1Chunk_sound StressBatch2.ok0 7892 (by decide))⟩,
  ⟨7893, .positive (stress1Chunk_sound StressBatch2.ok0 7893 (by decide))⟩,
  ⟨7895, .support (SupportBatch27.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok49 (by rfl) (by rfl))⟩,
  ⟨7896, .support (SupportBatch27.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok49 (by rfl) (by rfl))⟩,
  ⟨7897, .support (SupportBatch27.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok49 (by rfl) (by rfl))⟩,
  ⟨7898, .support (SupportBatch27.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok49 (by rfl) (by rfl))⟩,
  ⟨7899, .support (SupportBatch28.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok0 (by rfl) (by rfl))⟩,
  ⟨7901, .support (SupportBatch28.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok0 (by rfl) (by rfl))⟩,
  ⟨7902, .support (SupportBatch28.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok0 (by rfl) (by rfl))⟩,
  ⟨7903, .positive (stress1Chunk_sound StressBatch2.ok0 7903 (by decide))⟩,
  ⟨7904, .support (SupportBatch28.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok0 (by rfl) (by rfl))⟩,
  ⟨7905, .support (SupportBatch28.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok1 (by rfl) (by rfl))⟩,
  ⟨7906, .support (SupportBatch28.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok1 (by rfl) (by rfl))⟩,
  ⟨7907, .support (SupportBatch28.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok1 (by rfl) (by rfl))⟩,
  ⟨7908, .support (SupportBatch28.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok1 (by rfl) (by rfl))⟩,
  ⟨7909, .support (SupportBatch28.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok2 (by rfl) (by rfl))⟩,
  ⟨7911, .support (SupportBatch28.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok2 (by rfl) (by rfl))⟩,
  ⟨7912, .support (SupportBatch28.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok2 (by rfl) (by rfl))⟩,
  ⟨7913, .support (SupportBatch28.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok2 (by rfl) (by rfl))⟩,
  ⟨7914, .support (SupportBatch28.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok3 (by rfl) (by rfl))⟩,
  ⟨7915, .support (SupportBatch28.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block116.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block116.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes116
