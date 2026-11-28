module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block163
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch47
public import LinePackings.Certificates.Cases.Order11.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes163
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨23826, .support (SupportBatch47.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok46 (by rfl) (by rfl))⟩,
  ⟨23830, .support (SupportBatch47.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok46 (by rfl) (by rfl))⟩,
  ⟨23831, .support (SupportBatch47.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok47 (by rfl) (by rfl))⟩,
  ⟨23832, .support (SupportBatch47.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok47 (by rfl) (by rfl))⟩,
  ⟨23834, .support (SupportBatch47.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok47 (by rfl) (by rfl))⟩,
  ⟨23837, .support (SupportBatch47.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok47 (by rfl) (by rfl))⟩,
  ⟨23840, .support (SupportBatch47.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok48 (by rfl) (by rfl))⟩,
  ⟨23850, .support (SupportBatch47.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok48 (by rfl) (by rfl))⟩,
  ⟨23856, .support (SupportBatch47.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok48 (by rfl) (by rfl))⟩,
  ⟨23857, .support (SupportBatch47.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok48 (by rfl) (by rfl))⟩,
  ⟨23861, .support (SupportBatch47.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok49 (by rfl) (by rfl))⟩,
  ⟨23865, .support (SupportBatch47.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok49 (by rfl) (by rfl))⟩,
  ⟨23871, .support (SupportBatch48.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok0 (by rfl) (by rfl))⟩,
  ⟨23872, .support (SupportBatch48.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok0 (by rfl) (by rfl))⟩,
  ⟨23873, .support (SupportBatch48.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok0 (by rfl) (by rfl))⟩,
  ⟨23874, .support (SupportBatch48.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok0 (by rfl) (by rfl))⟩,
  ⟨23876, .support (SupportBatch48.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok1 (by rfl) (by rfl))⟩,
  ⟨23878, .support (SupportBatch48.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok1 (by rfl) (by rfl))⟩,
  ⟨23885, .support (SupportBatch48.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok1 (by rfl) (by rfl))⟩,
  ⟨23888, .support (SupportBatch48.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok1 (by rfl) (by rfl))⟩,
  ⟨23890, .support (SupportBatch48.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok2 (by rfl) (by rfl))⟩,
  ⟨23891, .support (SupportBatch48.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok2 (by rfl) (by rfl))⟩,
  ⟨23893, .support (SupportBatch48.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok2 (by rfl) (by rfl))⟩,
  ⟨23894, .support (SupportBatch48.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok2 (by rfl) (by rfl))⟩,
  ⟨23895, .support (SupportBatch48.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok3 (by rfl) (by rfl))⟩,
  ⟨23896, .support (SupportBatch48.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok3 (by rfl) (by rfl))⟩,
  ⟨23897, .support (SupportBatch48.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok3 (by rfl) (by rfl))⟩,
  ⟨23898, .support (SupportBatch48.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok3 (by rfl) (by rfl))⟩,
  ⟨23899, .support (SupportBatch48.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok4 (by rfl) (by rfl))⟩,
  ⟨23900, .support (SupportBatch48.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok4 (by rfl) (by rfl))⟩,
  ⟨23901, .support (SupportBatch48.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok4 (by rfl) (by rfl))⟩,
  ⟨23902, .support (SupportBatch48.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok4 (by rfl) (by rfl))⟩,
  ⟨23903, .support (SupportBatch48.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok5 (by rfl) (by rfl))⟩,
  ⟨23908, .support (SupportBatch48.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok5 (by rfl) (by rfl))⟩,
  ⟨23909, .support (SupportBatch48.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok5 (by rfl) (by rfl))⟩,
  ⟨23910, .support (SupportBatch48.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok5 (by rfl) (by rfl))⟩,
  ⟨23912, .support (SupportBatch48.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok6 (by rfl) (by rfl))⟩,
  ⟨23913, .support (SupportBatch48.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block163.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block163.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes163
