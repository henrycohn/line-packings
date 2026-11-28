module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block164
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes164
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨23914, .support (SupportBatch48.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok6 (by rfl) (by rfl))⟩,
  ⟨23919, .support (SupportBatch48.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok6 (by rfl) (by rfl))⟩,
  ⟨23921, .support (SupportBatch48.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok7 (by rfl) (by rfl))⟩,
  ⟨23925, .support (SupportBatch48.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok7 (by rfl) (by rfl))⟩,
  ⟨23927, .support (SupportBatch48.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok7 (by rfl) (by rfl))⟩,
  ⟨23928, .support (SupportBatch48.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok7 (by rfl) (by rfl))⟩,
  ⟨23935, .support (SupportBatch48.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok8 (by rfl) (by rfl))⟩,
  ⟨23939, .support (SupportBatch48.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok8 (by rfl) (by rfl))⟩,
  ⟨23941, .support (SupportBatch48.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok8 (by rfl) (by rfl))⟩,
  ⟨23945, .support (SupportBatch48.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok8 (by rfl) (by rfl))⟩,
  ⟨23960, .support (SupportBatch48.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok9 (by rfl) (by rfl))⟩,
  ⟨23964, .support (SupportBatch48.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok9 (by rfl) (by rfl))⟩,
  ⟨23968, .support (SupportBatch48.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok9 (by rfl) (by rfl))⟩,
  ⟨23970, .support (SupportBatch48.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok10 (by rfl) (by rfl))⟩,
  ⟨23986, .support (SupportBatch48.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok10 (by rfl) (by rfl))⟩,
  ⟨23988, .support (SupportBatch48.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok10 (by rfl) (by rfl))⟩,
  ⟨23992, .support (SupportBatch48.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok11 (by rfl) (by rfl))⟩,
  ⟨23993, .support (SupportBatch48.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok11 (by rfl) (by rfl))⟩,
  ⟨23994, .support (SupportBatch48.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok11 (by rfl) (by rfl))⟩,
  ⟨23995, .support (SupportBatch48.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok11 (by rfl) (by rfl))⟩,
  ⟨23998, .support (SupportBatch48.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok12 (by rfl) (by rfl))⟩,
  ⟨24004, .support (SupportBatch48.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok12 (by rfl) (by rfl))⟩,
  ⟨24009, .support (SupportBatch48.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok12 (by rfl) (by rfl))⟩,
  ⟨24010, .support (SupportBatch48.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok12 (by rfl) (by rfl))⟩,
  ⟨24012, .support (SupportBatch48.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok13 (by rfl) (by rfl))⟩,
  ⟨24014, .support (SupportBatch48.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok13 (by rfl) (by rfl))⟩,
  ⟨24021, .support (SupportBatch48.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok13 (by rfl) (by rfl))⟩,
  ⟨24023, .support (SupportBatch48.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok13 (by rfl) (by rfl))⟩,
  ⟨24025, .support (SupportBatch48.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok14 (by rfl) (by rfl))⟩,
  ⟨24027, .support (SupportBatch48.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block164.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block164.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes164
