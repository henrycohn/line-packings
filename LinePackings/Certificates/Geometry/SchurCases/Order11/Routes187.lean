module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block187
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes187
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨29823, .support (SupportBatch53.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok5 (by rfl) (by rfl))⟩,
  ⟨29842, .support (SupportBatch53.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok5 (by rfl) (by rfl))⟩,
  ⟨29845, .support (SupportBatch53.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok6 (by rfl) (by rfl))⟩,
  ⟨29846, .support (SupportBatch53.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok6 (by rfl) (by rfl))⟩,
  ⟨29847, .support (SupportBatch53.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok6 (by rfl) (by rfl))⟩,
  ⟨29848, .support (SupportBatch53.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok6 (by rfl) (by rfl))⟩,
  ⟨29849, .support (SupportBatch53.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok7 (by rfl) (by rfl))⟩,
  ⟨29852, .support (SupportBatch53.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok7 (by rfl) (by rfl))⟩,
  ⟨29855, .support (SupportBatch53.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok7 (by rfl) (by rfl))⟩,
  ⟨29858, .support (SupportBatch53.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok7 (by rfl) (by rfl))⟩,
  ⟨29871, .support (SupportBatch53.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok8 (by rfl) (by rfl))⟩,
  ⟨29877, .support (SupportBatch53.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok8 (by rfl) (by rfl))⟩,
  ⟨29907, .support (SupportBatch53.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok8 (by rfl) (by rfl))⟩,
  ⟨29911, .support (SupportBatch53.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok8 (by rfl) (by rfl))⟩,
  ⟨29913, .support (SupportBatch53.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok9 (by rfl) (by rfl))⟩,
  ⟨29919, .support (SupportBatch53.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok9 (by rfl) (by rfl))⟩,
  ⟨29921, .support (SupportBatch53.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok9 (by rfl) (by rfl))⟩,
  ⟨29923, .support (SupportBatch53.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok9 (by rfl) (by rfl))⟩,
  ⟨29924, .support (SupportBatch53.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok10 (by rfl) (by rfl))⟩,
  ⟨29987, .support (SupportBatch53.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok10 (by rfl) (by rfl))⟩,
  ⟨29991, .support (SupportBatch53.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok10 (by rfl) (by rfl))⟩,
  ⟨29993, .support (SupportBatch53.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok10 (by rfl) (by rfl))⟩,
  ⟨29996, .support (SupportBatch53.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok11 (by rfl) (by rfl))⟩,
  ⟨30001, .support (SupportBatch53.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok11 (by rfl) (by rfl))⟩,
  ⟨30004, .support (SupportBatch53.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok11 (by rfl) (by rfl))⟩,
  ⟨30007, .support (SupportBatch53.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok11 (by rfl) (by rfl))⟩,
  ⟨30009, .support (SupportBatch53.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok12 (by rfl) (by rfl))⟩,
  ⟨30010, .support (SupportBatch53.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok12 (by rfl) (by rfl))⟩,
  ⟨30027, .support (SupportBatch53.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok12 (by rfl) (by rfl))⟩,
  ⟨30032, .support (SupportBatch53.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok12 (by rfl) (by rfl))⟩,
  ⟨30033, .support (SupportBatch53.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block187.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block187.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes187
