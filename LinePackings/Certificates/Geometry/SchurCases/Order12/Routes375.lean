module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block375
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch74

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes375
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20753, .support (SupportBatch74.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok9 (by rfl) (by rfl))⟩,
  ⟨20755, .support (SupportBatch74.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok9 (by rfl) (by rfl))⟩,
  ⟨20756, .support (SupportBatch74.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok9 (by rfl) (by rfl))⟩,
  ⟨20765, .support (SupportBatch74.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok10 (by rfl) (by rfl))⟩,
  ⟨20766, .support (SupportBatch74.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok10 (by rfl) (by rfl))⟩,
  ⟨20771, .support (SupportBatch74.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok10 (by rfl) (by rfl))⟩,
  ⟨20773, .support (SupportBatch74.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok11 (by rfl) (by rfl))⟩,
  ⟨20774, .support (SupportBatch74.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok11 (by rfl) (by rfl))⟩,
  ⟨20781, .support (SupportBatch74.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok11 (by rfl) (by rfl))⟩,
  ⟨20782, .support (SupportBatch74.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok11 (by rfl) (by rfl))⟩,
  ⟨20784, .support (SupportBatch74.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok12 (by rfl) (by rfl))⟩,
  ⟨20785, .support (SupportBatch74.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok12 (by rfl) (by rfl))⟩,
  ⟨20786, .support (SupportBatch74.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok12 (by rfl) (by rfl))⟩,
  ⟨20787, .support (SupportBatch74.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok12 (by rfl) (by rfl))⟩,
  ⟨20788, .support (SupportBatch74.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok13 (by rfl) (by rfl))⟩,
  ⟨20790, .support (SupportBatch74.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok13 (by rfl) (by rfl))⟩,
  ⟨20794, .support (SupportBatch74.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok13 (by rfl) (by rfl))⟩,
  ⟨20797, .support (SupportBatch74.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok13 (by rfl) (by rfl))⟩,
  ⟨20801, .support (SupportBatch74.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok14 (by rfl) (by rfl))⟩,
  ⟨20803, .support (SupportBatch74.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok14 (by rfl) (by rfl))⟩,
  ⟨20804, .support (SupportBatch74.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok14 (by rfl) (by rfl))⟩,
  ⟨20811, .support (SupportBatch74.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok14 (by rfl) (by rfl))⟩,
  ⟨20813, .support (SupportBatch74.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok15 (by rfl) (by rfl))⟩,
  ⟨20814, .support (SupportBatch74.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok15 (by rfl) (by rfl))⟩,
  ⟨20815, .support (SupportBatch74.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok15 (by rfl) (by rfl))⟩,
  ⟨20817, .support (SupportBatch74.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok16 (by rfl) (by rfl))⟩,
  ⟨20820, .support (SupportBatch74.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok16 (by rfl) (by rfl))⟩,
  ⟨20821, .support (SupportBatch74.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok16 (by rfl) (by rfl))⟩,
  ⟨20829, .support (SupportBatch74.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok18 (by rfl) (by rfl))⟩,
  ⟨20830, .support (SupportBatch74.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block375.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block375.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes375
