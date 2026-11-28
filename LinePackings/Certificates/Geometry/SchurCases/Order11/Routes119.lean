module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block119
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes119
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16839, .support (SupportBatch37.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok8 (by rfl) (by rfl))⟩,
  ⟨16840, .support (SupportBatch37.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok9 (by rfl) (by rfl))⟩,
  ⟨16841, .support (SupportBatch37.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok9 (by rfl) (by rfl))⟩,
  ⟨16843, .support (SupportBatch37.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok9 (by rfl) (by rfl))⟩,
  ⟨16844, .support (SupportBatch37.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok9 (by rfl) (by rfl))⟩,
  ⟨16845, .support (SupportBatch37.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok10 (by rfl) (by rfl))⟩,
  ⟨16846, .support (SupportBatch37.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok10 (by rfl) (by rfl))⟩,
  ⟨16848, .support (SupportBatch37.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok10 (by rfl) (by rfl))⟩,
  ⟨16850, .support (SupportBatch37.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok10 (by rfl) (by rfl))⟩,
  ⟨16854, .support (SupportBatch37.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok11 (by rfl) (by rfl))⟩,
  ⟨16855, .support (SupportBatch37.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok11 (by rfl) (by rfl))⟩,
  ⟨16856, .support (SupportBatch37.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok11 (by rfl) (by rfl))⟩,
  ⟨16857, .support (SupportBatch37.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok11 (by rfl) (by rfl))⟩,
  ⟨16858, .support (SupportBatch37.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok12 (by rfl) (by rfl))⟩,
  ⟨16859, .support (SupportBatch37.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok12 (by rfl) (by rfl))⟩,
  ⟨16860, .support (SupportBatch37.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok12 (by rfl) (by rfl))⟩,
  ⟨16868, .support (SupportBatch37.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok13 (by rfl) (by rfl))⟩,
  ⟨16870, .support (SupportBatch37.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok13 (by rfl) (by rfl))⟩,
  ⟨16872, .support (SupportBatch37.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok13 (by rfl) (by rfl))⟩,
  ⟨16873, .support (SupportBatch37.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok13 (by rfl) (by rfl))⟩,
  ⟨16874, .support (SupportBatch37.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok14 (by rfl) (by rfl))⟩,
  ⟨16875, .support (SupportBatch37.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok14 (by rfl) (by rfl))⟩,
  ⟨16876, .support (SupportBatch37.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok14 (by rfl) (by rfl))⟩,
  ⟨16877, .support (SupportBatch37.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok14 (by rfl) (by rfl))⟩,
  ⟨16880, .support (SupportBatch37.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok15 (by rfl) (by rfl))⟩,
  ⟨16885, .support (SupportBatch37.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok16 (by rfl) (by rfl))⟩,
  ⟨16886, .support (SupportBatch37.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok16 (by rfl) (by rfl))⟩,
  ⟨16887, .support (SupportBatch37.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok16 (by rfl) (by rfl))⟩,
  ⟨16889, .support (SupportBatch37.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok17 (by rfl) (by rfl))⟩,
  ⟨16890, .support (SupportBatch37.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok17 (by rfl) (by rfl))⟩,
  ⟨16891, .support (SupportBatch37.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok17 (by rfl) (by rfl))⟩,
  ⟨16892, .support (SupportBatch37.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok17 (by rfl) (by rfl))⟩,
  ⟨16894, .support (SupportBatch37.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok18 (by rfl) (by rfl))⟩,
  ⟨16895, .support (SupportBatch37.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok18 (by rfl) (by rfl))⟩,
  ⟨16898, .support (SupportBatch37.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok18 (by rfl) (by rfl))⟩,
  ⟨16899, .support (SupportBatch37.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok19 (by rfl) (by rfl))⟩,
  ⟨16900, .support (SupportBatch37.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok19 (by rfl) (by rfl))⟩,
  ⟨16901, .support (SupportBatch37.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok19 (by rfl) (by rfl))⟩,
  ⟨16902, .support (SupportBatch37.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok19 (by rfl) (by rfl))⟩,
  ⟨16904, .support (SupportBatch37.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok20 (by rfl) (by rfl))⟩,
  ⟨16906, .support (SupportBatch37.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok20 (by rfl) (by rfl))⟩,
  ⟨16909, .support (SupportBatch37.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok21 (by rfl) (by rfl))⟩,
  ⟨16910, .support (SupportBatch37.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok21 (by rfl) (by rfl))⟩,
  ⟨16914, .support (SupportBatch37.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok21 (by rfl) (by rfl))⟩,
  ⟨16915, .support (SupportBatch37.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok22 (by rfl) (by rfl))⟩,
  ⟨16916, .support (SupportBatch37.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block119.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block119.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes119
