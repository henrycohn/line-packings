module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block122
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch37
public import LinePackings.Certificates.Cases.Order11.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes122
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17060, .support (SupportBatch37.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok47 (by rfl) (by rfl))⟩,
  ⟨17061, .support (SupportBatch37.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok47 (by rfl) (by rfl))⟩,
  ⟨17062, .support (SupportBatch37.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok47 (by rfl) (by rfl))⟩,
  ⟨17063, .support (SupportBatch37.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok48 (by rfl) (by rfl))⟩,
  ⟨17064, .support (SupportBatch37.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok48 (by rfl) (by rfl))⟩,
  ⟨17065, .support (SupportBatch37.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok48 (by rfl) (by rfl))⟩,
  ⟨17069, .support (SupportBatch37.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok48 (by rfl) (by rfl))⟩,
  ⟨17071, .support (SupportBatch37.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok49 (by rfl) (by rfl))⟩,
  ⟨17072, .support (SupportBatch37.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok49 (by rfl) (by rfl))⟩,
  ⟨17073, .support (SupportBatch37.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok49 (by rfl) (by rfl))⟩,
  ⟨17074, .support (SupportBatch37.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok49 (by rfl) (by rfl))⟩,
  ⟨17075, .support (SupportBatch38.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok0 (by rfl) (by rfl))⟩,
  ⟨17077, .support (SupportBatch38.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok0 (by rfl) (by rfl))⟩,
  ⟨17078, .support (SupportBatch38.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok0 (by rfl) (by rfl))⟩,
  ⟨17080, .support (SupportBatch38.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok0 (by rfl) (by rfl))⟩,
  ⟨17081, .support (SupportBatch38.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok1 (by rfl) (by rfl))⟩,
  ⟨17082, .support (SupportBatch38.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok1 (by rfl) (by rfl))⟩,
  ⟨17083, .support (SupportBatch38.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok1 (by rfl) (by rfl))⟩,
  ⟨17086, .support (SupportBatch38.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok1 (by rfl) (by rfl))⟩,
  ⟨17087, .support (SupportBatch38.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok2 (by rfl) (by rfl))⟩,
  ⟨17088, .support (SupportBatch38.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok2 (by rfl) (by rfl))⟩,
  ⟨17089, .support (SupportBatch38.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok2 (by rfl) (by rfl))⟩,
  ⟨17093, .support (SupportBatch38.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok3 (by rfl) (by rfl))⟩,
  ⟨17096, .support (SupportBatch38.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok4 (by rfl) (by rfl))⟩,
  ⟨17098, .support (SupportBatch38.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok4 (by rfl) (by rfl))⟩,
  ⟨17100, .support (SupportBatch38.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok5 (by rfl) (by rfl))⟩,
  ⟨17101, .support (SupportBatch38.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok5 (by rfl) (by rfl))⟩,
  ⟨17103, .support (SupportBatch38.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok5 (by rfl) (by rfl))⟩,
  ⟨17104, .support (SupportBatch38.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok5 (by rfl) (by rfl))⟩,
  ⟨17106, .support (SupportBatch38.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok6 (by rfl) (by rfl))⟩,
  ⟨17111, .support (SupportBatch38.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok6 (by rfl) (by rfl))⟩,
  ⟨17112, .support (SupportBatch38.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok6 (by rfl) (by rfl))⟩,
  ⟨17113, .support (SupportBatch38.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok6 (by rfl) (by rfl))⟩,
  ⟨17116, .support (SupportBatch38.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok7 (by rfl) (by rfl))⟩,
  ⟨17118, .support (SupportBatch38.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok7 (by rfl) (by rfl))⟩,
  ⟨17126, .support (SupportBatch38.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok7 (by rfl) (by rfl))⟩,
  ⟨17127, .support (SupportBatch38.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok7 (by rfl) (by rfl))⟩,
  ⟨17128, .support (SupportBatch38.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok8 (by rfl) (by rfl))⟩,
  ⟨17130, .support (SupportBatch38.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok8 (by rfl) (by rfl))⟩,
  ⟨17131, .support (SupportBatch38.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok8 (by rfl) (by rfl))⟩,
  ⟨17136, .support (SupportBatch38.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok9 (by rfl) (by rfl))⟩,
  ⟨17137, .support (SupportBatch38.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok9 (by rfl) (by rfl))⟩,
  ⟨17138, .support (SupportBatch38.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok9 (by rfl) (by rfl))⟩,
  ⟨17139, .support (SupportBatch38.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok9 (by rfl) (by rfl))⟩,
  ⟨17140, .support (SupportBatch38.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok10 (by rfl) (by rfl))⟩,
  ⟨17142, .support (SupportBatch38.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block122.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block122.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes122
