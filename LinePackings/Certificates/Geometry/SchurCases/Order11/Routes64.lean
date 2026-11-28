module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block64
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes64
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10834, .support (SupportBatch21.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok19 (by rfl) (by rfl))⟩,
  ⟨10835, .support (SupportBatch21.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok19 (by rfl) (by rfl))⟩,
  ⟨10836, .support (SupportBatch21.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok19 (by rfl) (by rfl))⟩,
  ⟨10837, .support (SupportBatch21.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok19 (by rfl) (by rfl))⟩,
  ⟨10838, .support (SupportBatch21.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok20 (by rfl) (by rfl))⟩,
  ⟨10840, .support (SupportBatch21.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok20 (by rfl) (by rfl))⟩,
  ⟨10841, .support (SupportBatch21.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok20 (by rfl) (by rfl))⟩,
  ⟨10842, .positive (stress1Chunk_sound StressBatch1.ok9 10842 (by decide))⟩,
  ⟨10843, .support (SupportBatch21.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok20 (by rfl) (by rfl))⟩,
  ⟨10844, .support (SupportBatch21.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok21 (by rfl) (by rfl))⟩,
  ⟨10845, .support (SupportBatch21.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok21 (by rfl) (by rfl))⟩,
  ⟨10846, .support (SupportBatch21.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok21 (by rfl) (by rfl))⟩,
  ⟨10847, .support (SupportBatch21.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok21 (by rfl) (by rfl))⟩,
  ⟨10848, .support (SupportBatch21.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok22 (by rfl) (by rfl))⟩,
  ⟨10851, .support (SupportBatch21.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok22 (by rfl) (by rfl))⟩,
  ⟨10852, .support (SupportBatch21.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok22 (by rfl) (by rfl))⟩,
  ⟨10853, .positive (stress1Chunk_sound StressBatch1.ok9 10853 (by decide))⟩,
  ⟨10854, .support (SupportBatch21.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok22 (by rfl) (by rfl))⟩,
  ⟨10855, .support (SupportBatch21.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok23 (by rfl) (by rfl))⟩,
  ⟨10856, .support (SupportBatch21.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok23 (by rfl) (by rfl))⟩,
  ⟨10857, .support (SupportBatch21.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok23 (by rfl) (by rfl))⟩,
  ⟨10858, .support (SupportBatch21.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok23 (by rfl) (by rfl))⟩,
  ⟨10859, .support (SupportBatch21.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok24 (by rfl) (by rfl))⟩,
  ⟨10860, .support (SupportBatch21.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok24 (by rfl) (by rfl))⟩,
  ⟨10861, .support (SupportBatch21.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok24 (by rfl) (by rfl))⟩,
  ⟨10862, .support (SupportBatch21.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok24 (by rfl) (by rfl))⟩,
  ⟨10863, .support (SupportBatch21.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok25 (by rfl) (by rfl))⟩,
  ⟨10864, .support (SupportBatch21.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok25 (by rfl) (by rfl))⟩,
  ⟨10865, .support (SupportBatch21.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok25 (by rfl) (by rfl))⟩,
  ⟨10866, .support (SupportBatch21.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok25 (by rfl) (by rfl))⟩,
  ⟨10867, .support (SupportBatch21.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok26 (by rfl) (by rfl))⟩,
  ⟨10868, .support (SupportBatch21.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok26 (by rfl) (by rfl))⟩,
  ⟨10869, .positive (stress1Chunk_sound StressBatch1.ok10 10869 (by decide))⟩,
  ⟨10870, .positive (stress1Chunk_sound StressBatch1.ok10 10870 (by decide))⟩,
  ⟨10871, .support (SupportBatch21.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok26 (by rfl) (by rfl))⟩,
  ⟨10872, .support (SupportBatch21.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok26 (by rfl) (by rfl))⟩,
  ⟨10873, .positive (stress1Chunk_sound StressBatch1.ok10 10873 (by decide))⟩,
  ⟨10874, .positive (stress1Chunk_sound StressBatch1.ok10 10874 (by decide))⟩,
  ⟨10875, .positive (stress1Chunk_sound StressBatch1.ok10 10875 (by decide))⟩,
  ⟨10876, .support (SupportBatch21.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok27 (by rfl) (by rfl))⟩,
  ⟨10877, .support (SupportBatch21.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok27 (by rfl) (by rfl))⟩,
  ⟨10878, .support (SupportBatch21.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok27 (by rfl) (by rfl))⟩,
  ⟨10879, .support (SupportBatch21.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok27 (by rfl) (by rfl))⟩,
  ⟨10880, .support (SupportBatch21.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok28 (by rfl) (by rfl))⟩,
  ⟨10882, .support (SupportBatch21.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok28 (by rfl) (by rfl))⟩,
  ⟨10883, .support (SupportBatch21.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok28 (by rfl) (by rfl))⟩,
  ⟨10884, .support (SupportBatch21.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok28 (by rfl) (by rfl))⟩,
  ⟨10885, .support (SupportBatch21.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok29 (by rfl) (by rfl))⟩,
  ⟨10886, .support (SupportBatch21.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok29 (by rfl) (by rfl))⟩,
  ⟨10887, .support (SupportBatch21.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok29 (by rfl) (by rfl))⟩,
  ⟨10888, .support (SupportBatch21.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok29 (by rfl) (by rfl))⟩,
  ⟨10889, .support (SupportBatch21.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok30 (by rfl) (by rfl))⟩,
  ⟨10890, .support (SupportBatch21.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok30 (by rfl) (by rfl))⟩,
  ⟨10892, .support (SupportBatch21.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok30 (by rfl) (by rfl))⟩,
  ⟨10893, .support (SupportBatch21.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok30 (by rfl) (by rfl))⟩,
  ⟨10894, .support (SupportBatch21.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok31 (by rfl) (by rfl))⟩,
  ⟨10895, .support (SupportBatch21.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok31 (by rfl) (by rfl))⟩,
  ⟨10896, .support (SupportBatch21.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok31 (by rfl) (by rfl))⟩,
  ⟨10898, .support (SupportBatch21.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok31 (by rfl) (by rfl))⟩,
  ⟨10903, .support (SupportBatch21.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok32 (by rfl) (by rfl))⟩,
  ⟨10905, .support (SupportBatch21.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok32 (by rfl) (by rfl))⟩,
  ⟨10906, .support (SupportBatch21.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok32 (by rfl) (by rfl))⟩,
  ⟨10907, .support (SupportBatch21.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok32 (by rfl) (by rfl))⟩,
  ⟨10908, .support (SupportBatch21.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok33 (by rfl) (by rfl))⟩,
  ⟨10909, .support (SupportBatch21.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok33 (by rfl) (by rfl))⟩,
  ⟨10910, .support (SupportBatch21.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok33 (by rfl) (by rfl))⟩,
  ⟨10911, .support (SupportBatch21.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok33 (by rfl) (by rfl))⟩,
  ⟨10912, .support (SupportBatch21.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok34 (by rfl) (by rfl))⟩,
  ⟨10913, .support (SupportBatch21.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok34 (by rfl) (by rfl))⟩,
  ⟨10914, .support (SupportBatch21.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok34 (by rfl) (by rfl))⟩,
  ⟨10915, .support (SupportBatch21.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok34 (by rfl) (by rfl))⟩,
  ⟨10917, .support (SupportBatch21.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok35 (by rfl) (by rfl))⟩,
  ⟨10918, .support (SupportBatch21.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok35 (by rfl) (by rfl))⟩,
  ⟨10919, .support (SupportBatch21.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok35 (by rfl) (by rfl))⟩,
  ⟨10921, .support (SupportBatch21.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok36 (by rfl) (by rfl))⟩,
  ⟨10922, .support (SupportBatch21.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok36 (by rfl) (by rfl))⟩,
  ⟨10923, .support (SupportBatch21.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok36 (by rfl) (by rfl))⟩,
  ⟨10924, .support (SupportBatch21.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block64.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block64.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes64
