module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block182
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes182
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨27256, .support (SupportBatch52.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok0 (by rfl) (by rfl))⟩,
  ⟨27258, .support (SupportBatch52.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok1 (by rfl) (by rfl))⟩,
  ⟨27262, .support (SupportBatch52.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok1 (by rfl) (by rfl))⟩,
  ⟨27263, .support (SupportBatch52.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok2 (by rfl) (by rfl))⟩,
  ⟨27322, .support (SupportBatch52.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok2 (by rfl) (by rfl))⟩,
  ⟨27350, .support (SupportBatch52.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok3 (by rfl) (by rfl))⟩,
  ⟨27358, .support (SupportBatch52.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok3 (by rfl) (by rfl))⟩,
  ⟨27363, .support (SupportBatch52.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok3 (by rfl) (by rfl))⟩,
  ⟨27364, .support (SupportBatch52.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok3 (by rfl) (by rfl))⟩,
  ⟨27365, .support (SupportBatch52.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok4 (by rfl) (by rfl))⟩,
  ⟨27367, .support (SupportBatch52.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok4 (by rfl) (by rfl))⟩,
  ⟨27385, .support (SupportBatch52.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok4 (by rfl) (by rfl))⟩,
  ⟨27387, .support (SupportBatch52.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok4 (by rfl) (by rfl))⟩,
  ⟨27401, .support (SupportBatch52.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok5 (by rfl) (by rfl))⟩,
  ⟨27403, .support (SupportBatch52.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok5 (by rfl) (by rfl))⟩,
  ⟨27406, .support (SupportBatch52.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok5 (by rfl) (by rfl))⟩,
  ⟨27409, .support (SupportBatch52.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok5 (by rfl) (by rfl))⟩,
  ⟨27411, .support (SupportBatch52.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok6 (by rfl) (by rfl))⟩,
  ⟨27435, .support (SupportBatch52.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok6 (by rfl) (by rfl))⟩,
  ⟨27450, .support (SupportBatch52.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok6 (by rfl) (by rfl))⟩,
  ⟨27480, .support (SupportBatch52.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok6 (by rfl) (by rfl))⟩,
  ⟨27559, .support (SupportBatch52.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok7 (by rfl) (by rfl))⟩,
  ⟨27597, .support (SupportBatch52.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok7 (by rfl) (by rfl))⟩,
  ⟨27602, .support (SupportBatch52.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok7 (by rfl) (by rfl))⟩,
  ⟨27607, .support (SupportBatch52.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok8 (by rfl) (by rfl))⟩,
  ⟨27629, .support (SupportBatch52.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok8 (by rfl) (by rfl))⟩,
  ⟨27630, .support (SupportBatch52.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok8 (by rfl) (by rfl))⟩,
  ⟨27644, .support (SupportBatch52.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok9 (by rfl) (by rfl))⟩,
  ⟨27653, .support (SupportBatch52.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok9 (by rfl) (by rfl))⟩,
  ⟨27655, .support (SupportBatch52.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok9 (by rfl) (by rfl))⟩,
  ⟨27657, .support (SupportBatch52.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok9 (by rfl) (by rfl))⟩,
  ⟨27658, .support (SupportBatch52.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok10 (by rfl) (by rfl))⟩,
  ⟨27661, .support (SupportBatch52.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok10 (by rfl) (by rfl))⟩,
  ⟨27665, .support (SupportBatch52.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok10 (by rfl) (by rfl))⟩,
  ⟨27667, .support (SupportBatch52.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block182.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block182.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes182
