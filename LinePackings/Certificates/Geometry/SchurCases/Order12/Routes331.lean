module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block331
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch67

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes331
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18844, .support (SupportBatch67.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok8 (by rfl) (by rfl))⟩,
  ⟨18847, .support (SupportBatch67.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok9 (by rfl) (by rfl))⟩,
  ⟨18848, .support (SupportBatch67.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok9 (by rfl) (by rfl))⟩,
  ⟨18849, .support (SupportBatch67.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok9 (by rfl) (by rfl))⟩,
  ⟨18850, .support (SupportBatch67.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok9 (by rfl) (by rfl))⟩,
  ⟨18851, .support (SupportBatch67.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok10 (by rfl) (by rfl))⟩,
  ⟨18852, .support (SupportBatch67.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok10 (by rfl) (by rfl))⟩,
  ⟨18853, .support (SupportBatch67.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok10 (by rfl) (by rfl))⟩,
  ⟨18854, .support (SupportBatch67.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok10 (by rfl) (by rfl))⟩,
  ⟨18855, .support (SupportBatch67.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok11 (by rfl) (by rfl))⟩,
  ⟨18856, .support (SupportBatch67.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok11 (by rfl) (by rfl))⟩,
  ⟨18857, .support (SupportBatch67.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok11 (by rfl) (by rfl))⟩,
  ⟨18858, .support (SupportBatch67.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok11 (by rfl) (by rfl))⟩,
  ⟨18859, .support (SupportBatch67.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok12 (by rfl) (by rfl))⟩,
  ⟨18860, .support (SupportBatch67.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok12 (by rfl) (by rfl))⟩,
  ⟨18861, .support (SupportBatch67.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok12 (by rfl) (by rfl))⟩,
  ⟨18862, .support (SupportBatch67.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok12 (by rfl) (by rfl))⟩,
  ⟨18863, .support (SupportBatch67.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok13 (by rfl) (by rfl))⟩,
  ⟨18864, .support (SupportBatch67.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok13 (by rfl) (by rfl))⟩,
  ⟨18865, .support (SupportBatch67.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok13 (by rfl) (by rfl))⟩,
  ⟨18866, .support (SupportBatch67.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok13 (by rfl) (by rfl))⟩,
  ⟨18867, .support (SupportBatch67.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok14 (by rfl) (by rfl))⟩,
  ⟨18868, .support (SupportBatch67.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok14 (by rfl) (by rfl))⟩,
  ⟨18869, .support (SupportBatch67.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok14 (by rfl) (by rfl))⟩,
  ⟨18870, .support (SupportBatch67.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok14 (by rfl) (by rfl))⟩,
  ⟨18871, .support (SupportBatch67.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok15 (by rfl) (by rfl))⟩,
  ⟨18872, .support (SupportBatch67.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok15 (by rfl) (by rfl))⟩,
  ⟨18873, .support (SupportBatch67.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok15 (by rfl) (by rfl))⟩,
  ⟨18874, .support (SupportBatch67.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok15 (by rfl) (by rfl))⟩,
  ⟨18875, .support (SupportBatch67.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok16 (by rfl) (by rfl))⟩,
  ⟨18876, .support (SupportBatch67.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok16 (by rfl) (by rfl))⟩,
  ⟨18878, .support (SupportBatch67.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok16 (by rfl) (by rfl))⟩,
  ⟨18879, .support (SupportBatch67.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok16 (by rfl) (by rfl))⟩,
  ⟨18880, .support (SupportBatch67.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok17 (by rfl) (by rfl))⟩,
  ⟨18881, .support (SupportBatch67.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok17 (by rfl) (by rfl))⟩,
  ⟨18885, .support (SupportBatch67.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok18 (by rfl) (by rfl))⟩,
  ⟨18886, .support (SupportBatch67.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok18 (by rfl) (by rfl))⟩,
  ⟨18888, .support (SupportBatch67.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch67.ok19 (by rfl) (by rfl))⟩,
  ⟨18890, .support (SupportBatch67.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch67.ok19 (by rfl) (by rfl))⟩,
  ⟨18892, .support (SupportBatch67.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch67.ok19 (by rfl) (by rfl))⟩,
  ⟨18893, .support (SupportBatch67.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch67.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block331.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block331.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes331
