module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block296
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch61

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes296
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17597, .support (SupportBatch61.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok22 (by rfl) (by rfl))⟩,
  ⟨17601, .support (SupportBatch61.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok22 (by rfl) (by rfl))⟩,
  ⟨17602, .support (SupportBatch61.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok23 (by rfl) (by rfl))⟩,
  ⟨17603, .support (SupportBatch61.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok23 (by rfl) (by rfl))⟩,
  ⟨17604, .support (SupportBatch61.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok23 (by rfl) (by rfl))⟩,
  ⟨17608, .support (SupportBatch61.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok24 (by rfl) (by rfl))⟩,
  ⟨17613, .support (SupportBatch61.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok24 (by rfl) (by rfl))⟩,
  ⟨17624, .support (SupportBatch61.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok24 (by rfl) (by rfl))⟩,
  ⟨17632, .support (SupportBatch61.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok25 (by rfl) (by rfl))⟩,
  ⟨17637, .support (SupportBatch61.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok25 (by rfl) (by rfl))⟩,
  ⟨17641, .support (SupportBatch61.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok25 (by rfl) (by rfl))⟩,
  ⟨17643, .support (SupportBatch61.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok26 (by rfl) (by rfl))⟩,
  ⟨17644, .support (SupportBatch61.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok26 (by rfl) (by rfl))⟩,
  ⟨17670, .support (SupportBatch61.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok26 (by rfl) (by rfl))⟩,
  ⟨17671, .support (SupportBatch61.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok27 (by rfl) (by rfl))⟩,
  ⟨17673, .support (SupportBatch61.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok27 (by rfl) (by rfl))⟩,
  ⟨17685, .support (SupportBatch61.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok27 (by rfl) (by rfl))⟩,
  ⟨17693, .support (SupportBatch61.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok27 (by rfl) (by rfl))⟩,
  ⟨17708, .support (SupportBatch61.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok28 (by rfl) (by rfl))⟩,
  ⟨17709, .support (SupportBatch61.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok28 (by rfl) (by rfl))⟩,
  ⟨17710, .support (SupportBatch61.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok28 (by rfl) (by rfl))⟩,
  ⟨17711, .support (SupportBatch61.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok28 (by rfl) (by rfl))⟩,
  ⟨17712, .support (SupportBatch61.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok29 (by rfl) (by rfl))⟩,
  ⟨17714, .support (SupportBatch61.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch61.ok29 (by rfl) (by rfl))⟩,
  ⟨17715, .support (SupportBatch61.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch61.ok29 (by rfl) (by rfl))⟩,
  ⟨17716, .support (SupportBatch61.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch61.ok29 (by rfl) (by rfl))⟩,
  ⟨17717, .support (SupportBatch61.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch61.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block296.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block296.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes296
