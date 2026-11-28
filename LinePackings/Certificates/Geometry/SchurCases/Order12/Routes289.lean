module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block289
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch60

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes289
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17140, .support (SupportBatch60.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok11 (by rfl) (by rfl))⟩,
  ⟨17141, .support (SupportBatch60.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok11 (by rfl) (by rfl))⟩,
  ⟨17142, .support (SupportBatch60.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok11 (by rfl) (by rfl))⟩,
  ⟨17144, .support (SupportBatch60.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok11 (by rfl) (by rfl))⟩,
  ⟨17145, .support (SupportBatch60.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok12 (by rfl) (by rfl))⟩,
  ⟨17146, .support (SupportBatch60.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok12 (by rfl) (by rfl))⟩,
  ⟨17161, .support (SupportBatch60.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok15 (by rfl) (by rfl))⟩,
  ⟨17163, .support (SupportBatch60.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok15 (by rfl) (by rfl))⟩,
  ⟨17165, .support (SupportBatch60.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok15 (by rfl) (by rfl))⟩,
  ⟨17167, .support (SupportBatch60.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok16 (by rfl) (by rfl))⟩,
  ⟨17169, .support (SupportBatch60.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok16 (by rfl) (by rfl))⟩,
  ⟨17182, .support (SupportBatch60.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok16 (by rfl) (by rfl))⟩,
  ⟨17183, .support (SupportBatch60.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok16 (by rfl) (by rfl))⟩,
  ⟨17185, .support (SupportBatch60.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok17 (by rfl) (by rfl))⟩,
  ⟨17186, .support (SupportBatch60.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch60.ok17 (by rfl) (by rfl))⟩,
  ⟨17194, .support (SupportBatch60.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch60.ok17 (by rfl) (by rfl))⟩,
  ⟨17195, .support (SupportBatch60.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch60.ok17 (by rfl) (by rfl))⟩,
  ⟨17196, .support (SupportBatch60.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch60.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block289.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block289.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes289
