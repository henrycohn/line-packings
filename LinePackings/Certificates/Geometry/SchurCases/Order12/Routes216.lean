module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block216
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes216
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12526, .support (SupportBatch46.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok20 (by rfl) (by rfl))⟩,
  ⟨12527, .support (SupportBatch46.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok20 (by rfl) (by rfl))⟩,
  ⟨12528, .support (SupportBatch46.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok20 (by rfl) (by rfl))⟩,
  ⟨12529, .support (SupportBatch46.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok21 (by rfl) (by rfl))⟩,
  ⟨12530, .support (SupportBatch46.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok21 (by rfl) (by rfl))⟩,
  ⟨12531, .support (SupportBatch46.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok21 (by rfl) (by rfl))⟩,
  ⟨12532, .support (SupportBatch46.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok21 (by rfl) (by rfl))⟩,
  ⟨12533, .support (SupportBatch46.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok22 (by rfl) (by rfl))⟩,
  ⟨12534, .support (SupportBatch46.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok22 (by rfl) (by rfl))⟩,
  ⟨12535, .support (SupportBatch46.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok22 (by rfl) (by rfl))⟩,
  ⟨12536, .support (SupportBatch46.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok22 (by rfl) (by rfl))⟩,
  ⟨12537, .support (SupportBatch46.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok23 (by rfl) (by rfl))⟩,
  ⟨12538, .support (SupportBatch46.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok23 (by rfl) (by rfl))⟩,
  ⟨12539, .support (SupportBatch46.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok23 (by rfl) (by rfl))⟩,
  ⟨12540, .support (SupportBatch46.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok23 (by rfl) (by rfl))⟩,
  ⟨12542, .support (SupportBatch46.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok24 (by rfl) (by rfl))⟩,
  ⟨12543, .support (SupportBatch46.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok24 (by rfl) (by rfl))⟩,
  ⟨12544, .support (SupportBatch46.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok24 (by rfl) (by rfl))⟩,
  ⟨12545, .support (SupportBatch46.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok24 (by rfl) (by rfl))⟩,
  ⟨12546, .support (SupportBatch46.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok25 (by rfl) (by rfl))⟩,
  ⟨12547, .support (SupportBatch46.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok25 (by rfl) (by rfl))⟩,
  ⟨12548, .support (SupportBatch46.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok25 (by rfl) (by rfl))⟩,
  ⟨12549, .support (SupportBatch46.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok25 (by rfl) (by rfl))⟩,
  ⟨12550, .support (SupportBatch46.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok26 (by rfl) (by rfl))⟩,
  ⟨12551, .support (SupportBatch46.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok26 (by rfl) (by rfl))⟩,
  ⟨12552, .support (SupportBatch46.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok26 (by rfl) (by rfl))⟩,
  ⟨12553, .support (SupportBatch46.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok26 (by rfl) (by rfl))⟩,
  ⟨12554, .support (SupportBatch46.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok27 (by rfl) (by rfl))⟩,
  ⟨12555, .support (SupportBatch46.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok27 (by rfl) (by rfl))⟩,
  ⟨12556, .support (SupportBatch46.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok27 (by rfl) (by rfl))⟩,
  ⟨12557, .support (SupportBatch46.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok27 (by rfl) (by rfl))⟩,
  ⟨12558, .support (SupportBatch46.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok28 (by rfl) (by rfl))⟩,
  ⟨12559, .support (SupportBatch46.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok28 (by rfl) (by rfl))⟩,
  ⟨12560, .support (SupportBatch46.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok28 (by rfl) (by rfl))⟩,
  ⟨12561, .support (SupportBatch46.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok28 (by rfl) (by rfl))⟩,
  ⟨12562, .support (SupportBatch46.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok29 (by rfl) (by rfl))⟩,
  ⟨12563, .support (SupportBatch46.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok29 (by rfl) (by rfl))⟩,
  ⟨12564, .support (SupportBatch46.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok29 (by rfl) (by rfl))⟩,
  ⟨12565, .support (SupportBatch46.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok29 (by rfl) (by rfl))⟩,
  ⟨12566, .support (SupportBatch46.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok30 (by rfl) (by rfl))⟩,
  ⟨12567, .support (SupportBatch46.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok30 (by rfl) (by rfl))⟩,
  ⟨12569, .support (SupportBatch46.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok30 (by rfl) (by rfl))⟩,
  ⟨12570, .support (SupportBatch46.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block216.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block216.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes216
