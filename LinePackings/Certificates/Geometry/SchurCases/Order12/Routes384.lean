module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block384
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch75

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes384
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21503, .support (SupportBatch75.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok22 (by rfl) (by rfl))⟩,
  ⟨21505, .support (SupportBatch75.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok22 (by rfl) (by rfl))⟩,
  ⟨21506, .support (SupportBatch75.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok22 (by rfl) (by rfl))⟩,
  ⟨21508, .support (SupportBatch75.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok23 (by rfl) (by rfl))⟩,
  ⟨21509, .support (SupportBatch75.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok23 (by rfl) (by rfl))⟩,
  ⟨21510, .support (SupportBatch75.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok23 (by rfl) (by rfl))⟩,
  ⟨21512, .support (SupportBatch75.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok23 (by rfl) (by rfl))⟩,
  ⟨21515, .support (SupportBatch75.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok24 (by rfl) (by rfl))⟩,
  ⟨21516, .support (SupportBatch75.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok24 (by rfl) (by rfl))⟩,
  ⟨21517, .support (SupportBatch75.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok25 (by rfl) (by rfl))⟩,
  ⟨21518, .support (SupportBatch75.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok25 (by rfl) (by rfl))⟩,
  ⟨21519, .support (SupportBatch75.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok25 (by rfl) (by rfl))⟩,
  ⟨21520, .support (SupportBatch75.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok25 (by rfl) (by rfl))⟩,
  ⟨21521, .support (SupportBatch75.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok26 (by rfl) (by rfl))⟩,
  ⟨21522, .support (SupportBatch75.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok26 (by rfl) (by rfl))⟩,
  ⟨21524, .support (SupportBatch75.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok26 (by rfl) (by rfl))⟩,
  ⟨21529, .support (SupportBatch75.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok27 (by rfl) (by rfl))⟩,
  ⟨21534, .support (SupportBatch75.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok27 (by rfl) (by rfl))⟩,
  ⟨21537, .support (SupportBatch75.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok27 (by rfl) (by rfl))⟩,
  ⟨21542, .support (SupportBatch75.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok28 (by rfl) (by rfl))⟩,
  ⟨21546, .support (SupportBatch75.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok28 (by rfl) (by rfl))⟩,
  ⟨21548, .support (SupportBatch75.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok28 (by rfl) (by rfl))⟩,
  ⟨21549, .support (SupportBatch75.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok28 (by rfl) (by rfl))⟩,
  ⟨21550, .support (SupportBatch75.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block384.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block384.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes384
