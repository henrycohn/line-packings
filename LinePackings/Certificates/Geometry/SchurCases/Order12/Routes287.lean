module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block287
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch60

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes287
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17000, .support (SupportBatch60.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok0 (by rfl) (by rfl))⟩,
  ⟨17017, .support (SupportBatch60.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok0 (by rfl) (by rfl))⟩,
  ⟨17027, .support (SupportBatch60.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok0 (by rfl) (by rfl))⟩,
  ⟨17028, .support (SupportBatch60.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok0 (by rfl) (by rfl))⟩,
  ⟨17039, .support (SupportBatch60.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok1 (by rfl) (by rfl))⟩,
  ⟨17044, .support (SupportBatch60.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok1 (by rfl) (by rfl))⟩,
  ⟨17054, .support (SupportBatch60.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok1 (by rfl) (by rfl))⟩,
  ⟨17056, .support (SupportBatch60.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok1 (by rfl) (by rfl))⟩,
  ⟨17057, .support (SupportBatch60.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok2 (by rfl) (by rfl))⟩,
  ⟨17066, .support (SupportBatch60.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok2 (by rfl) (by rfl))⟩,
  ⟨17067, .support (SupportBatch60.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok2 (by rfl) (by rfl))⟩,
  ⟨17068, .support (SupportBatch60.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok3 (by rfl) (by rfl))⟩,
  ⟨17073, .support (SupportBatch60.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok3 (by rfl) (by rfl))⟩,
  ⟨17074, .support (SupportBatch60.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok3 (by rfl) (by rfl))⟩,
  ⟨17075, .support (SupportBatch60.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok3 (by rfl) (by rfl))⟩,
  ⟨17076, .support (SupportBatch60.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok4 (by rfl) (by rfl))⟩,
  ⟨17078, .support (SupportBatch60.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok4 (by rfl) (by rfl))⟩,
  ⟨17082, .support (SupportBatch60.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok4 (by rfl) (by rfl))⟩,
  ⟨17084, .support (SupportBatch60.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok4 (by rfl) (by rfl))⟩,
  ⟨17085, .support (SupportBatch60.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok5 (by rfl) (by rfl))⟩,
  ⟨17086, .support (SupportBatch60.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok5 (by rfl) (by rfl))⟩,
  ⟨17088, .support (SupportBatch60.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block287.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block287.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes287
