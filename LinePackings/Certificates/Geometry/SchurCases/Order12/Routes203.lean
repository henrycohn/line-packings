module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block203
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch43
public import LinePackings.Certificates.Cases.Order12.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes203
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11958, .support (SupportBatch43.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok48 (by rfl) (by rfl))⟩,
  ⟨11959, .support (SupportBatch43.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok48 (by rfl) (by rfl))⟩,
  ⟨11960, .support (SupportBatch43.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok49 (by rfl) (by rfl))⟩,
  ⟨11961, .support (SupportBatch43.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok49 (by rfl) (by rfl))⟩,
  ⟨11962, .support (SupportBatch43.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok49 (by rfl) (by rfl))⟩,
  ⟨11963, .support (SupportBatch43.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok49 (by rfl) (by rfl))⟩,
  ⟨11965, .support (SupportBatch44.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok0 (by rfl) (by rfl))⟩,
  ⟨11966, .support (SupportBatch44.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok0 (by rfl) (by rfl))⟩,
  ⟨11967, .support (SupportBatch44.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok0 (by rfl) (by rfl))⟩,
  ⟨11970, .support (SupportBatch44.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok1 (by rfl) (by rfl))⟩,
  ⟨11971, .support (SupportBatch44.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok1 (by rfl) (by rfl))⟩,
  ⟨11972, .support (SupportBatch44.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok1 (by rfl) (by rfl))⟩,
  ⟨11974, .support (SupportBatch44.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok2 (by rfl) (by rfl))⟩,
  ⟨11978, .support (SupportBatch44.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok2 (by rfl) (by rfl))⟩,
  ⟨11979, .support (SupportBatch44.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok3 (by rfl) (by rfl))⟩,
  ⟨11981, .support (SupportBatch44.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok3 (by rfl) (by rfl))⟩,
  ⟨11990, .support (SupportBatch44.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok5 (by rfl) (by rfl))⟩,
  ⟨11991, .support (SupportBatch44.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok5 (by rfl) (by rfl))⟩,
  ⟨11992, .support (SupportBatch44.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok6 (by rfl) (by rfl))⟩,
  ⟨11993, .support (SupportBatch44.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok6 (by rfl) (by rfl))⟩,
  ⟨11994, .support (SupportBatch44.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok6 (by rfl) (by rfl))⟩,
  ⟨11995, .support (SupportBatch44.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok6 (by rfl) (by rfl))⟩,
  ⟨11996, .support (SupportBatch44.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok7 (by rfl) (by rfl))⟩,
  ⟨11999, .support (SupportBatch44.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok7 (by rfl) (by rfl))⟩,
  ⟨12001, .support (SupportBatch44.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block203.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block203.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes203
