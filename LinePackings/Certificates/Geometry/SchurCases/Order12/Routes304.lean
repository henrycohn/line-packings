module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block304
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch63

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes304
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨18009, .support (SupportBatch63.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok0 (by rfl) (by rfl))⟩,
  ⟨18010, .support (SupportBatch63.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok0 (by rfl) (by rfl))⟩,
  ⟨18012, .support (SupportBatch63.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok0 (by rfl) (by rfl))⟩,
  ⟨18014, .support (SupportBatch63.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok0 (by rfl) (by rfl))⟩,
  ⟨18015, .support (SupportBatch63.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok1 (by rfl) (by rfl))⟩,
  ⟨18017, .support (SupportBatch63.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok1 (by rfl) (by rfl))⟩,
  ⟨18018, .support (SupportBatch63.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok1 (by rfl) (by rfl))⟩,
  ⟨18019, .support (SupportBatch63.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok1 (by rfl) (by rfl))⟩,
  ⟨18022, .support (SupportBatch63.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok2 (by rfl) (by rfl))⟩,
  ⟨18024, .support (SupportBatch63.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok2 (by rfl) (by rfl))⟩,
  ⟨18026, .support (SupportBatch63.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok3 (by rfl) (by rfl))⟩,
  ⟨18043, .support (SupportBatch63.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok4 (by rfl) (by rfl))⟩,
  ⟨18044, .support (SupportBatch63.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok4 (by rfl) (by rfl))⟩,
  ⟨18045, .support (SupportBatch63.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok4 (by rfl) (by rfl))⟩,
  ⟨18046, .support (SupportBatch63.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok4 (by rfl) (by rfl))⟩,
  ⟨18050, .support (SupportBatch63.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok5 (by rfl) (by rfl))⟩,
  ⟨18051, .support (SupportBatch63.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok5 (by rfl) (by rfl))⟩,
  ⟨18052, .support (SupportBatch63.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok5 (by rfl) (by rfl))⟩,
  ⟨18053, .support (SupportBatch63.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch63.ok5 (by rfl) (by rfl))⟩,
  ⟨18055, .support (SupportBatch63.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch63.ok6 (by rfl) (by rfl))⟩,
  ⟨18056, .support (SupportBatch63.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch63.ok6 (by rfl) (by rfl))⟩,
  ⟨18057, .support (SupportBatch63.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch63.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block304.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block304.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes304
