module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block87
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes87
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5849, .support (SupportBatch21.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok1 (by rfl) (by rfl))⟩,
  ⟨5850, .positive (stress1Chunk_sound StressBatch1.ok9 5850 (by decide))⟩,
  ⟨5851, .support (SupportBatch21.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok1 (by rfl) (by rfl))⟩,
  ⟨5852, .support (SupportBatch21.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok2 (by rfl) (by rfl))⟩,
  ⟨5853, .support (SupportBatch21.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok2 (by rfl) (by rfl))⟩,
  ⟨5854, .support (SupportBatch21.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok2 (by rfl) (by rfl))⟩,
  ⟨5855, .support (SupportBatch21.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok2 (by rfl) (by rfl))⟩,
  ⟨5856, .support (SupportBatch21.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok3 (by rfl) (by rfl))⟩,
  ⟨5857, .support (SupportBatch21.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok3 (by rfl) (by rfl))⟩,
  ⟨5860, .support (SupportBatch21.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok3 (by rfl) (by rfl))⟩,
  ⟨5861, .support (SupportBatch21.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok3 (by rfl) (by rfl))⟩,
  ⟨5862, .support (SupportBatch21.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok4 (by rfl) (by rfl))⟩,
  ⟨5863, .support (SupportBatch21.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok4 (by rfl) (by rfl))⟩,
  ⟨5864, .support (SupportBatch21.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok4 (by rfl) (by rfl))⟩,
  ⟨5865, .support (SupportBatch21.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok4 (by rfl) (by rfl))⟩,
  ⟨5866, .support (SupportBatch21.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok5 (by rfl) (by rfl))⟩,
  ⟨5867, .support (SupportBatch21.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok5 (by rfl) (by rfl))⟩,
  ⟨5868, .support (SupportBatch21.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok5 (by rfl) (by rfl))⟩,
  ⟨5869, .support (SupportBatch21.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok5 (by rfl) (by rfl))⟩,
  ⟨5870, .support (SupportBatch21.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok6 (by rfl) (by rfl))⟩,
  ⟨5871, .support (SupportBatch21.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok6 (by rfl) (by rfl))⟩,
  ⟨5872, .support (SupportBatch21.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok6 (by rfl) (by rfl))⟩,
  ⟨5875, .support (SupportBatch21.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok6 (by rfl) (by rfl))⟩,
  ⟨5876, .support (SupportBatch21.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok7 (by rfl) (by rfl))⟩,
  ⟨5877, .support (SupportBatch21.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok7 (by rfl) (by rfl))⟩,
  ⟨5878, .support (SupportBatch21.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok7 (by rfl) (by rfl))⟩,
  ⟨5879, .support (SupportBatch21.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok7 (by rfl) (by rfl))⟩,
  ⟨5880, .support (SupportBatch21.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok8 (by rfl) (by rfl))⟩,
  ⟨5881, .support (SupportBatch21.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok8 (by rfl) (by rfl))⟩,
  ⟨5882, .support (SupportBatch21.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok8 (by rfl) (by rfl))⟩,
  ⟨5883, .support (SupportBatch21.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok8 (by rfl) (by rfl))⟩,
  ⟨5884, .support (SupportBatch21.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok9 (by rfl) (by rfl))⟩,
  ⟨5885, .support (SupportBatch21.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok9 (by rfl) (by rfl))⟩,
  ⟨5886, .support (SupportBatch21.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok9 (by rfl) (by rfl))⟩,
  ⟨5887, .support (SupportBatch21.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok9 (by rfl) (by rfl))⟩,
  ⟨5888, .support (SupportBatch21.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok10 (by rfl) (by rfl))⟩,
  ⟨5889, .support (SupportBatch21.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok10 (by rfl) (by rfl))⟩,
  ⟨5890, .positive (stress1Chunk_sound StressBatch1.ok9 5890 (by decide))⟩,
  ⟨5891, .positive (stress1Chunk_sound StressBatch1.ok9 5891 (by decide))⟩,
  ⟨5892, .positive (stress1Chunk_sound StressBatch1.ok9 5892 (by decide))⟩,
  ⟨5893, .positive (stress1Chunk_sound StressBatch1.ok9 5893 (by decide))⟩,
  ⟨5894, .positive (stress1Chunk_sound StressBatch1.ok9 5894 (by decide))⟩,
  ⟨5895, .support (SupportBatch21.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok10 (by rfl) (by rfl))⟩,
  ⟨5896, .support (SupportBatch21.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok10 (by rfl) (by rfl))⟩,
  ⟨5897, .support (SupportBatch21.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok11 (by rfl) (by rfl))⟩,
  ⟨5898, .support (SupportBatch21.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok11 (by rfl) (by rfl))⟩,
  ⟨5899, .support (SupportBatch21.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok11 (by rfl) (by rfl))⟩,
  ⟨5900, .support (SupportBatch21.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok11 (by rfl) (by rfl))⟩,
  ⟨5901, .support (SupportBatch21.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok12 (by rfl) (by rfl))⟩,
  ⟨5902, .support (SupportBatch21.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok12 (by rfl) (by rfl))⟩,
  ⟨5903, .support (SupportBatch21.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok12 (by rfl) (by rfl))⟩,
  ⟨5904, .support (SupportBatch21.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok12 (by rfl) (by rfl))⟩,
  ⟨5905, .support (SupportBatch21.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok13 (by rfl) (by rfl))⟩,
  ⟨5906, .support (SupportBatch21.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block87.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block87.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes87
