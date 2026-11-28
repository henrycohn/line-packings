module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block183
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch39
public import LinePackings.Certificates.Cases.Order12.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes183
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10965, .support (SupportBatch39.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok47 (by rfl) (by rfl))⟩,
  ⟨10967, .support (SupportBatch39.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok48 (by rfl) (by rfl))⟩,
  ⟨10968, .support (SupportBatch39.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok48 (by rfl) (by rfl))⟩,
  ⟨10969, .support (SupportBatch39.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok48 (by rfl) (by rfl))⟩,
  ⟨10970, .support (SupportBatch39.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok48 (by rfl) (by rfl))⟩,
  ⟨10971, .support (SupportBatch39.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok49 (by rfl) (by rfl))⟩,
  ⟨10973, .support (SupportBatch39.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok49 (by rfl) (by rfl))⟩,
  ⟨10975, .support (SupportBatch39.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok49 (by rfl) (by rfl))⟩,
  ⟨10976, .support (SupportBatch39.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok49 (by rfl) (by rfl))⟩,
  ⟨10977, .support (SupportBatch40.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok0 (by rfl) (by rfl))⟩,
  ⟨10978, .support (SupportBatch40.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok0 (by rfl) (by rfl))⟩,
  ⟨10979, .support (SupportBatch40.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok0 (by rfl) (by rfl))⟩,
  ⟨10980, .support (SupportBatch40.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok0 (by rfl) (by rfl))⟩,
  ⟨10982, .support (SupportBatch40.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok1 (by rfl) (by rfl))⟩,
  ⟨10983, .support (SupportBatch40.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok1 (by rfl) (by rfl))⟩,
  ⟨10984, .support (SupportBatch40.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok1 (by rfl) (by rfl))⟩,
  ⟨10985, .support (SupportBatch40.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok1 (by rfl) (by rfl))⟩,
  ⟨10987, .support (SupportBatch40.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok2 (by rfl) (by rfl))⟩,
  ⟨10988, .support (SupportBatch40.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok2 (by rfl) (by rfl))⟩,
  ⟨10990, .support (SupportBatch40.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok2 (by rfl) (by rfl))⟩,
  ⟨10994, .support (SupportBatch40.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok2 (by rfl) (by rfl))⟩,
  ⟨10995, .support (SupportBatch40.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok3 (by rfl) (by rfl))⟩,
  ⟨10997, .support (SupportBatch40.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok3 (by rfl) (by rfl))⟩,
  ⟨10999, .support (SupportBatch40.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok3 (by rfl) (by rfl))⟩,
  ⟨11000, .support (SupportBatch40.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok3 (by rfl) (by rfl))⟩,
  ⟨11005, .support (SupportBatch40.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok4 (by rfl) (by rfl))⟩,
  ⟨11006, .support (SupportBatch40.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok4 (by rfl) (by rfl))⟩,
  ⟨11007, .support (SupportBatch40.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block183.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block183.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes183
