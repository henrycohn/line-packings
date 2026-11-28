module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block106
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch33
public import LinePackings.Certificates.Cases.Order11.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes106
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15889, .support (SupportBatch33.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok48 (by rfl) (by rfl))⟩,
  ⟨15890, .support (SupportBatch33.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok48 (by rfl) (by rfl))⟩,
  ⟨15892, .support (SupportBatch33.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok49 (by rfl) (by rfl))⟩,
  ⟨15893, .support (SupportBatch33.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok49 (by rfl) (by rfl))⟩,
  ⟨15894, .support (SupportBatch33.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok49 (by rfl) (by rfl))⟩,
  ⟨15895, .support (SupportBatch33.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok49 (by rfl) (by rfl))⟩,
  ⟨15896, .support (SupportBatch34.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok0 (by rfl) (by rfl))⟩,
  ⟨15898, .support (SupportBatch34.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok0 (by rfl) (by rfl))⟩,
  ⟨15899, .support (SupportBatch34.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok0 (by rfl) (by rfl))⟩,
  ⟨15901, .support (SupportBatch34.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok0 (by rfl) (by rfl))⟩,
  ⟨15902, .support (SupportBatch34.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok1 (by rfl) (by rfl))⟩,
  ⟨15904, .support (SupportBatch34.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok1 (by rfl) (by rfl))⟩,
  ⟨15905, .support (SupportBatch34.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok1 (by rfl) (by rfl))⟩,
  ⟨15906, .support (SupportBatch34.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok1 (by rfl) (by rfl))⟩,
  ⟨15907, .support (SupportBatch34.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok2 (by rfl) (by rfl))⟩,
  ⟨15910, .support (SupportBatch34.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok2 (by rfl) (by rfl))⟩,
  ⟨15911, .support (SupportBatch34.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok2 (by rfl) (by rfl))⟩,
  ⟨15912, .support (SupportBatch34.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok2 (by rfl) (by rfl))⟩,
  ⟨15914, .support (SupportBatch34.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok3 (by rfl) (by rfl))⟩,
  ⟨15915, .support (SupportBatch34.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok3 (by rfl) (by rfl))⟩,
  ⟨15916, .support (SupportBatch34.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok3 (by rfl) (by rfl))⟩,
  ⟨15917, .support (SupportBatch34.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok3 (by rfl) (by rfl))⟩,
  ⟨15923, .support (SupportBatch34.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok4 (by rfl) (by rfl))⟩,
  ⟨15924, .support (SupportBatch34.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok4 (by rfl) (by rfl))⟩,
  ⟨15925, .support (SupportBatch34.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok4 (by rfl) (by rfl))⟩,
  ⟨15929, .support (SupportBatch34.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok5 (by rfl) (by rfl))⟩,
  ⟨15930, .support (SupportBatch34.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok5 (by rfl) (by rfl))⟩,
  ⟨15931, .support (SupportBatch34.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok5 (by rfl) (by rfl))⟩,
  ⟨15932, .support (SupportBatch34.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok6 (by rfl) (by rfl))⟩,
  ⟨15934, .support (SupportBatch34.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok6 (by rfl) (by rfl))⟩,
  ⟨15935, .support (SupportBatch34.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok6 (by rfl) (by rfl))⟩,
  ⟨15937, .support (SupportBatch34.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok6 (by rfl) (by rfl))⟩,
  ⟨15938, .support (SupportBatch34.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok7 (by rfl) (by rfl))⟩,
  ⟨15939, .support (SupportBatch34.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok7 (by rfl) (by rfl))⟩,
  ⟨15940, .support (SupportBatch34.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok7 (by rfl) (by rfl))⟩,
  ⟨15942, .support (SupportBatch34.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok7 (by rfl) (by rfl))⟩,
  ⟨15943, .support (SupportBatch34.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok8 (by rfl) (by rfl))⟩,
  ⟨15945, .support (SupportBatch34.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok8 (by rfl) (by rfl))⟩,
  ⟨15946, .support (SupportBatch34.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok8 (by rfl) (by rfl))⟩,
  ⟨15947, .support (SupportBatch34.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok8 (by rfl) (by rfl))⟩,
  ⟨15950, .support (SupportBatch34.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok9 (by rfl) (by rfl))⟩,
  ⟨15951, .support (SupportBatch34.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok9 (by rfl) (by rfl))⟩,
  ⟨15952, .support (SupportBatch34.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok10 (by rfl) (by rfl))⟩,
  ⟨15953, .support (SupportBatch34.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok10 (by rfl) (by rfl))⟩,
  ⟨15955, .support (SupportBatch34.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block106.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block106.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes106
