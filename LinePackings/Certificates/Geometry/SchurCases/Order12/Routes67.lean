module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block67
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch16

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes67
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4722, .support (SupportBatch16.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok16 (by rfl) (by rfl))⟩,
  ⟨4723, .support (SupportBatch16.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok16 (by rfl) (by rfl))⟩,
  ⟨4724, .support (SupportBatch16.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok16 (by rfl) (by rfl))⟩,
  ⟨4726, .support (SupportBatch16.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok17 (by rfl) (by rfl))⟩,
  ⟨4727, .support (SupportBatch16.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok17 (by rfl) (by rfl))⟩,
  ⟨4728, .support (SupportBatch16.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok17 (by rfl) (by rfl))⟩,
  ⟨4729, .support (SupportBatch16.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok17 (by rfl) (by rfl))⟩,
  ⟨4730, .support (SupportBatch16.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok18 (by rfl) (by rfl))⟩,
  ⟨4731, .support (SupportBatch16.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok18 (by rfl) (by rfl))⟩,
  ⟨4732, .support (SupportBatch16.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok18 (by rfl) (by rfl))⟩,
  ⟨4733, .support (SupportBatch16.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok18 (by rfl) (by rfl))⟩,
  ⟨4734, .support (SupportBatch16.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok19 (by rfl) (by rfl))⟩,
  ⟨4735, .support (SupportBatch16.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok19 (by rfl) (by rfl))⟩,
  ⟨4736, .support (SupportBatch16.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok19 (by rfl) (by rfl))⟩,
  ⟨4737, .support (SupportBatch16.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok19 (by rfl) (by rfl))⟩,
  ⟨4738, .support (SupportBatch16.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok20 (by rfl) (by rfl))⟩,
  ⟨4739, .support (SupportBatch16.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok20 (by rfl) (by rfl))⟩,
  ⟨4740, .support (SupportBatch16.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok20 (by rfl) (by rfl))⟩,
  ⟨4742, .support (SupportBatch16.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok20 (by rfl) (by rfl))⟩,
  ⟨4743, .support (SupportBatch16.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok21 (by rfl) (by rfl))⟩,
  ⟨4744, .support (SupportBatch16.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok21 (by rfl) (by rfl))⟩,
  ⟨4745, .support (SupportBatch16.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok21 (by rfl) (by rfl))⟩,
  ⟨4747, .support (SupportBatch16.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok21 (by rfl) (by rfl))⟩,
  ⟨4748, .support (SupportBatch16.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok22 (by rfl) (by rfl))⟩,
  ⟨4750, .support (SupportBatch16.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok22 (by rfl) (by rfl))⟩,
  ⟨4751, .support (SupportBatch16.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok22 (by rfl) (by rfl))⟩,
  ⟨4752, .support (SupportBatch16.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok23 (by rfl) (by rfl))⟩,
  ⟨4753, .support (SupportBatch16.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok23 (by rfl) (by rfl))⟩,
  ⟨4754, .positive (stress1Chunk_sound StressBatch1.ok3 4754 (by decide))⟩,
  ⟨4755, .support (SupportBatch16.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok23 (by rfl) (by rfl))⟩,
  ⟨4756, .support (SupportBatch16.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok23 (by rfl) (by rfl))⟩,
  ⟨4757, .support (SupportBatch16.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok24 (by rfl) (by rfl))⟩,
  ⟨4758, .support (SupportBatch16.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok24 (by rfl) (by rfl))⟩,
  ⟨4759, .support (SupportBatch16.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok24 (by rfl) (by rfl))⟩,
  ⟨4760, .support (SupportBatch16.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok24 (by rfl) (by rfl))⟩,
  ⟨4761, .support (SupportBatch16.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok25 (by rfl) (by rfl))⟩,
  ⟨4762, .support (SupportBatch16.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok25 (by rfl) (by rfl))⟩,
  ⟨4763, .support (SupportBatch16.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok25 (by rfl) (by rfl))⟩,
  ⟨4764, .support (SupportBatch16.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block67.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block67.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes67
