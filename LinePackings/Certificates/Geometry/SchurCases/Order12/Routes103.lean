module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block103
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch24

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes103
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6826, .support (SupportBatch24.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok23 (by rfl) (by rfl))⟩,
  ⟨6828, .support (SupportBatch24.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok23 (by rfl) (by rfl))⟩,
  ⟨6829, .support (SupportBatch24.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok23 (by rfl) (by rfl))⟩,
  ⟨6830, .support (SupportBatch24.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok24 (by rfl) (by rfl))⟩,
  ⟨6833, .support (SupportBatch24.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok24 (by rfl) (by rfl))⟩,
  ⟨6834, .positive (stress1Chunk_sound StressBatch1.ok11 6834 (by decide))⟩,
  ⟨6835, .support (SupportBatch24.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok25 (by rfl) (by rfl))⟩,
  ⟨6837, .positive (stress1Chunk_sound StressBatch1.ok11 6837 (by decide))⟩,
  ⟨6838, .support (SupportBatch24.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok25 (by rfl) (by rfl))⟩,
  ⟨6839, .support (SupportBatch24.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok25 (by rfl) (by rfl))⟩,
  ⟨6840, .support (SupportBatch24.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok25 (by rfl) (by rfl))⟩,
  ⟨6841, .support (SupportBatch24.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok26 (by rfl) (by rfl))⟩,
  ⟨6842, .support (SupportBatch24.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok26 (by rfl) (by rfl))⟩,
  ⟨6843, .support (SupportBatch24.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok26 (by rfl) (by rfl))⟩,
  ⟨6844, .support (SupportBatch24.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok26 (by rfl) (by rfl))⟩,
  ⟨6845, .support (SupportBatch24.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok27 (by rfl) (by rfl))⟩,
  ⟨6849, .support (SupportBatch24.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok27 (by rfl) (by rfl))⟩,
  ⟨6850, .support (SupportBatch24.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok27 (by rfl) (by rfl))⟩,
  ⟨6851, .support (SupportBatch24.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok27 (by rfl) (by rfl))⟩,
  ⟨6852, .support (SupportBatch24.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok28 (by rfl) (by rfl))⟩,
  ⟨6853, .support (SupportBatch24.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok28 (by rfl) (by rfl))⟩,
  ⟨6854, .support (SupportBatch24.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok28 (by rfl) (by rfl))⟩,
  ⟨6855, .support (SupportBatch24.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok28 (by rfl) (by rfl))⟩,
  ⟨6856, .support (SupportBatch24.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok29 (by rfl) (by rfl))⟩,
  ⟨6857, .positive (stress1Chunk_sound StressBatch1.ok11 6857 (by decide))⟩,
  ⟨6858, .positive (stress1Chunk_sound StressBatch1.ok11 6858 (by decide))⟩,
  ⟨6869, .support (SupportBatch24.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok29 (by rfl) (by rfl))⟩,
  ⟨6880, .support (SupportBatch24.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok29 (by rfl) (by rfl))⟩,
  ⟨6881, .support (SupportBatch24.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok29 (by rfl) (by rfl))⟩,
  ⟨6883, .support (SupportBatch24.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok30 (by rfl) (by rfl))⟩,
  ⟨6885, .support (SupportBatch24.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok30 (by rfl) (by rfl))⟩,
  ⟨6889, .support (SupportBatch24.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok30 (by rfl) (by rfl))⟩,
  ⟨6893, .support (SupportBatch24.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok30 (by rfl) (by rfl))⟩,
  ⟨6894, .support (SupportBatch24.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok31 (by rfl) (by rfl))⟩,
  ⟨6901, .support (SupportBatch24.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok31 (by rfl) (by rfl))⟩,
  ⟨6903, .support (SupportBatch24.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok31 (by rfl) (by rfl))⟩,
  ⟨6908, .support (SupportBatch24.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok31 (by rfl) (by rfl))⟩,
  ⟨6909, .support (SupportBatch24.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok32 (by rfl) (by rfl))⟩,
  ⟨6910, .support (SupportBatch24.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok32 (by rfl) (by rfl))⟩,
  ⟨6911, .positive (stress1Chunk_sound StressBatch1.ok11 6911 (by decide))⟩,
  ⟨6912, .positive (stress1Chunk_sound StressBatch1.ok12 6912 (by decide))⟩,
  ⟨6913, .support (SupportBatch24.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok32 (by rfl) (by rfl))⟩,
  ⟨6914, .support (SupportBatch24.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok32 (by rfl) (by rfl))⟩,
  ⟨6915, .positive (stress1Chunk_sound StressBatch1.ok12 6915 (by decide))⟩,
  ⟨6916, .positive (stress1Chunk_sound StressBatch1.ok12 6916 (by decide))⟩,
  ⟨6917, .positive (stress1Chunk_sound StressBatch1.ok12 6917 (by decide))⟩,
  ⟨6919, .positive (stress1Chunk_sound StressBatch1.ok12 6919 (by decide))⟩,
  ⟨6920, .support (SupportBatch24.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok33 (by rfl) (by rfl))⟩,
  ⟨6921, .support (SupportBatch24.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok33 (by rfl) (by rfl))⟩,
  ⟨6923, .support (SupportBatch24.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok33 (by rfl) (by rfl))⟩,
  ⟨6924, .support (SupportBatch24.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok33 (by rfl) (by rfl))⟩,
  ⟨6925, .support (SupportBatch24.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok34 (by rfl) (by rfl))⟩,
  ⟨6926, .support (SupportBatch24.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok34 (by rfl) (by rfl))⟩,
  ⟨6927, .support (SupportBatch24.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok34 (by rfl) (by rfl))⟩,
  ⟨6928, .support (SupportBatch24.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok34 (by rfl) (by rfl))⟩,
  ⟨6929, .support (SupportBatch24.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok35 (by rfl) (by rfl))⟩,
  ⟨6930, .support (SupportBatch24.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok35 (by rfl) (by rfl))⟩,
  ⟨6931, .support (SupportBatch24.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok35 (by rfl) (by rfl))⟩,
  ⟨6932, .support (SupportBatch24.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok35 (by rfl) (by rfl))⟩,
  ⟨6933, .support (SupportBatch24.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok36 (by rfl) (by rfl))⟩,
  ⟨6934, .support (SupportBatch24.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok36 (by rfl) (by rfl))⟩,
  ⟨6935, .support (SupportBatch24.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok36 (by rfl) (by rfl))⟩,
  ⟨6936, .support (SupportBatch24.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok36 (by rfl) (by rfl))⟩,
  ⟨6937, .support (SupportBatch24.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok37 (by rfl) (by rfl))⟩,
  ⟨6939, .support (SupportBatch24.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok37 (by rfl) (by rfl))⟩,
  ⟨6940, .support (SupportBatch24.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok37 (by rfl) (by rfl))⟩,
  ⟨6941, .support (SupportBatch24.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok37 (by rfl) (by rfl))⟩,
  ⟨6942, .support (SupportBatch24.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block103.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block103.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes103
