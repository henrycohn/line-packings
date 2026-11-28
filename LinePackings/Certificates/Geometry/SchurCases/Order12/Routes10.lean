module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block10
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes10
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨802, .support (SupportBatch3.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨803, .support (SupportBatch3.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok2 (by rfl) (by rfl))⟩,
  ⟨805, .support (SupportBatch3.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok2 (by rfl) (by rfl))⟩,
  ⟨807, .support (SupportBatch3.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok2 (by rfl) (by rfl))⟩,
  ⟨809, .support (SupportBatch3.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨810, .support (SupportBatch3.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨811, .support (SupportBatch3.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨813, .support (SupportBatch3.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok3 (by rfl) (by rfl))⟩,
  ⟨814, .support (SupportBatch3.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨815, .support (SupportBatch3.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨817, .support (SupportBatch3.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨818, .support (SupportBatch3.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok4 (by rfl) (by rfl))⟩,
  ⟨819, .support (SupportBatch3.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨820, .support (SupportBatch3.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨821, .support (SupportBatch3.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨822, .support (SupportBatch3.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok5 (by rfl) (by rfl))⟩,
  ⟨823, .support (SupportBatch3.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨824, .support (SupportBatch3.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨826, .support (SupportBatch3.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨827, .support (SupportBatch3.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok6 (by rfl) (by rfl))⟩,
  ⟨828, .support (SupportBatch3.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨834, .support (SupportBatch3.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨836, .support (SupportBatch3.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨837, .support (SupportBatch3.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok7 (by rfl) (by rfl))⟩,
  ⟨839, .support (SupportBatch3.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨840, .support (SupportBatch3.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨841, .support (SupportBatch3.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨843, .support (SupportBatch3.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok8 (by rfl) (by rfl))⟩,
  ⟨845, .support (SupportBatch3.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨850, .support (SupportBatch3.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨851, .support (SupportBatch3.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok9 (by rfl) (by rfl))⟩,
  ⟨854, .support (SupportBatch3.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨856, .support (SupportBatch3.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨859, .support (SupportBatch3.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨861, .support (SupportBatch3.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok10 (by rfl) (by rfl))⟩,
  ⟨862, .support (SupportBatch3.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨863, .support (SupportBatch3.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨864, .support (SupportBatch3.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨865, .support (SupportBatch3.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok11 (by rfl) (by rfl))⟩,
  ⟨866, .support (SupportBatch3.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨867, .support (SupportBatch3.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨868, .support (SupportBatch3.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨869, .support (SupportBatch3.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok12 (by rfl) (by rfl))⟩,
  ⟨870, .support (SupportBatch3.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨871, .support (SupportBatch3.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨872, .support (SupportBatch3.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨873, .support (SupportBatch3.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok13 (by rfl) (by rfl))⟩,
  ⟨874, .support (SupportBatch3.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block10.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block10.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes10
