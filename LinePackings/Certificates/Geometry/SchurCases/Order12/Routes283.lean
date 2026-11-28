module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block283
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch59

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes283
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16598, .support (SupportBatch59.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok16 (by rfl) (by rfl))⟩,
  ⟨16603, .support (SupportBatch59.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok16 (by rfl) (by rfl))⟩,
  ⟨16615, .support (SupportBatch59.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok16 (by rfl) (by rfl))⟩,
  ⟨16617, .support (SupportBatch59.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok17 (by rfl) (by rfl))⟩,
  ⟨16635, .support (SupportBatch59.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok17 (by rfl) (by rfl))⟩,
  ⟨16642, .support (SupportBatch59.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok17 (by rfl) (by rfl))⟩,
  ⟨16643, .support (SupportBatch59.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok17 (by rfl) (by rfl))⟩,
  ⟨16645, .support (SupportBatch59.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok18 (by rfl) (by rfl))⟩,
  ⟨16646, .support (SupportBatch59.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok18 (by rfl) (by rfl))⟩,
  ⟨16650, .support (SupportBatch59.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok19 (by rfl) (by rfl))⟩,
  ⟨16652, .support (SupportBatch59.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok19 (by rfl) (by rfl))⟩,
  ⟨16657, .support (SupportBatch59.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok19 (by rfl) (by rfl))⟩,
  ⟨16659, .support (SupportBatch59.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok19 (by rfl) (by rfl))⟩,
  ⟨16660, .support (SupportBatch59.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok20 (by rfl) (by rfl))⟩,
  ⟨16661, .support (SupportBatch59.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok20 (by rfl) (by rfl))⟩,
  ⟨16663, .support (SupportBatch59.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok20 (by rfl) (by rfl))⟩,
  ⟨16666, .support (SupportBatch59.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok21 (by rfl) (by rfl))⟩,
  ⟨16667, .support (SupportBatch59.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok21 (by rfl) (by rfl))⟩,
  ⟨16668, .support (SupportBatch59.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok21 (by rfl) (by rfl))⟩,
  ⟨16669, .support (SupportBatch59.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok21 (by rfl) (by rfl))⟩,
  ⟨16671, .support (SupportBatch59.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok22 (by rfl) (by rfl))⟩,
  ⟨16672, .support (SupportBatch59.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok22 (by rfl) (by rfl))⟩,
  ⟨16675, .support (SupportBatch59.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok22 (by rfl) (by rfl))⟩,
  ⟨16676, .support (SupportBatch59.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok23 (by rfl) (by rfl))⟩,
  ⟨16679, .support (SupportBatch59.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok23 (by rfl) (by rfl))⟩,
  ⟨16685, .support (SupportBatch59.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok24 (by rfl) (by rfl))⟩,
  ⟨16691, .support (SupportBatch59.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok25 (by rfl) (by rfl))⟩,
  ⟨16695, .support (SupportBatch59.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok25 (by rfl) (by rfl))⟩,
  ⟨16696, .support (SupportBatch59.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok25 (by rfl) (by rfl))⟩,
  ⟨16699, .support (SupportBatch59.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block283.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block283.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes283
