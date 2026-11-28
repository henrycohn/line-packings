module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block144
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch43
public import LinePackings.Certificates.Cases.Order11.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes144
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨19840, .support (SupportBatch43.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok42 (by rfl) (by rfl))⟩,
  ⟨19842, .support (SupportBatch43.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok42 (by rfl) (by rfl))⟩,
  ⟨19844, .support (SupportBatch43.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok42 (by rfl) (by rfl))⟩,
  ⟨19860, .support (SupportBatch43.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok43 (by rfl) (by rfl))⟩,
  ⟨19861, .support (SupportBatch43.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok43 (by rfl) (by rfl))⟩,
  ⟨19870, .support (SupportBatch43.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok44 (by rfl) (by rfl))⟩,
  ⟨19872, .support (SupportBatch43.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok44 (by rfl) (by rfl))⟩,
  ⟨19873, .support (SupportBatch43.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok44 (by rfl) (by rfl))⟩,
  ⟨19875, .support (SupportBatch43.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok45 (by rfl) (by rfl))⟩,
  ⟨19879, .support (SupportBatch43.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok45 (by rfl) (by rfl))⟩,
  ⟨19881, .support (SupportBatch43.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok45 (by rfl) (by rfl))⟩,
  ⟨19889, .support (SupportBatch43.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok45 (by rfl) (by rfl))⟩,
  ⟨19890, .support (SupportBatch43.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok46 (by rfl) (by rfl))⟩,
  ⟨19892, .support (SupportBatch43.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok46 (by rfl) (by rfl))⟩,
  ⟨19893, .support (SupportBatch43.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok46 (by rfl) (by rfl))⟩,
  ⟨19895, .support (SupportBatch43.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok46 (by rfl) (by rfl))⟩,
  ⟨19896, .support (SupportBatch43.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok47 (by rfl) (by rfl))⟩,
  ⟨19897, .support (SupportBatch43.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok47 (by rfl) (by rfl))⟩,
  ⟨19902, .support (SupportBatch43.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok47 (by rfl) (by rfl))⟩,
  ⟨19903, .support (SupportBatch43.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok47 (by rfl) (by rfl))⟩,
  ⟨19916, .support (SupportBatch43.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok48 (by rfl) (by rfl))⟩,
  ⟨19918, .support (SupportBatch43.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok48 (by rfl) (by rfl))⟩,
  ⟨19921, .support (SupportBatch43.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok48 (by rfl) (by rfl))⟩,
  ⟨19931, .support (SupportBatch43.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok48 (by rfl) (by rfl))⟩,
  ⟨19942, .support (SupportBatch43.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok49 (by rfl) (by rfl))⟩,
  ⟨19946, .support (SupportBatch43.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok49 (by rfl) (by rfl))⟩,
  ⟨19963, .support (SupportBatch43.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok49 (by rfl) (by rfl))⟩,
  ⟨19964, .support (SupportBatch43.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok49 (by rfl) (by rfl))⟩,
  ⟨19981, .support (SupportBatch44.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok0 (by rfl) (by rfl))⟩,
  ⟨19982, .support (SupportBatch44.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok0 (by rfl) (by rfl))⟩,
  ⟨19984, .support (SupportBatch44.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok0 (by rfl) (by rfl))⟩,
  ⟨19988, .support (SupportBatch44.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok0 (by rfl) (by rfl))⟩,
  ⟨19989, .support (SupportBatch44.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok1 (by rfl) (by rfl))⟩,
  ⟨19995, .support (SupportBatch44.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok1 (by rfl) (by rfl))⟩,
  ⟨20027, .support (SupportBatch44.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok1 (by rfl) (by rfl))⟩,
  ⟨20029, .support (SupportBatch44.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok1 (by rfl) (by rfl))⟩,
  ⟨20044, .support (SupportBatch44.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok2 (by rfl) (by rfl))⟩,
  ⟨20054, .support (SupportBatch44.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok2 (by rfl) (by rfl))⟩,
  ⟨20055, .support (SupportBatch44.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok2 (by rfl) (by rfl))⟩,
  ⟨20060, .support (SupportBatch44.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok2 (by rfl) (by rfl))⟩,
  ⟨20063, .support (SupportBatch44.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok3 (by rfl) (by rfl))⟩,
  ⟨20064, .support (SupportBatch44.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok3 (by rfl) (by rfl))⟩,
  ⟨20111, .support (SupportBatch44.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok3 (by rfl) (by rfl))⟩,
  ⟨20114, .support (SupportBatch44.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok3 (by rfl) (by rfl))⟩,
  ⟨20124, .support (SupportBatch44.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok4 (by rfl) (by rfl))⟩,
  ⟨20127, .support (SupportBatch44.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok4 (by rfl) (by rfl))⟩,
  ⟨20131, .support (SupportBatch44.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok4 (by rfl) (by rfl))⟩,
  ⟨20137, .support (SupportBatch44.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok4 (by rfl) (by rfl))⟩,
  ⟨20141, .support (SupportBatch44.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok5 (by rfl) (by rfl))⟩,
  ⟨20180, .support (SupportBatch44.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok5 (by rfl) (by rfl))⟩,
  ⟨20182, .support (SupportBatch44.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok5 (by rfl) (by rfl))⟩,
  ⟨20183, .support (SupportBatch44.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok5 (by rfl) (by rfl))⟩,
  ⟨20202, .support (SupportBatch44.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block144.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block144.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes144
