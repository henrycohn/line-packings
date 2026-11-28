module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block99
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch23

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes99
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6534, .support (SupportBatch23.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok24 (by rfl) (by rfl))⟩,
  ⟨6535, .support (SupportBatch23.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok25 (by rfl) (by rfl))⟩,
  ⟨6538, .support (SupportBatch23.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok25 (by rfl) (by rfl))⟩,
  ⟨6544, .support (SupportBatch23.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok25 (by rfl) (by rfl))⟩,
  ⟨6545, .support (SupportBatch23.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok25 (by rfl) (by rfl))⟩,
  ⟨6546, .support (SupportBatch23.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok26 (by rfl) (by rfl))⟩,
  ⟨6547, .support (SupportBatch23.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok26 (by rfl) (by rfl))⟩,
  ⟨6550, .support (SupportBatch23.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok26 (by rfl) (by rfl))⟩,
  ⟨6558, .support (SupportBatch23.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok26 (by rfl) (by rfl))⟩,
  ⟨6559, .support (SupportBatch23.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok27 (by rfl) (by rfl))⟩,
  ⟨6566, .support (SupportBatch23.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok28 (by rfl) (by rfl))⟩,
  ⟨6570, .support (SupportBatch23.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok28 (by rfl) (by rfl))⟩,
  ⟨6571, .support (SupportBatch23.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok29 (by rfl) (by rfl))⟩,
  ⟨6573, .support (SupportBatch23.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok29 (by rfl) (by rfl))⟩,
  ⟨6574, .support (SupportBatch23.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok29 (by rfl) (by rfl))⟩,
  ⟨6578, .support (SupportBatch23.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok29 (by rfl) (by rfl))⟩,
  ⟨6580, .support (SupportBatch23.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok30 (by rfl) (by rfl))⟩,
  ⟨6582, .support (SupportBatch23.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok30 (by rfl) (by rfl))⟩,
  ⟨6583, .support (SupportBatch23.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok30 (by rfl) (by rfl))⟩,
  ⟨6584, .support (SupportBatch23.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok31 (by rfl) (by rfl))⟩,
  ⟨6586, .support (SupportBatch23.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok31 (by rfl) (by rfl))⟩,
  ⟨6591, .support (SupportBatch23.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok32 (by rfl) (by rfl))⟩,
  ⟨6592, .support (SupportBatch23.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok32 (by rfl) (by rfl))⟩,
  ⟨6594, .support (SupportBatch23.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok32 (by rfl) (by rfl))⟩,
  ⟨6595, .support (SupportBatch23.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok32 (by rfl) (by rfl))⟩,
  ⟨6598, .support (SupportBatch23.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok33 (by rfl) (by rfl))⟩,
  ⟨6601, .support (SupportBatch23.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok34 (by rfl) (by rfl))⟩,
  ⟨6603, .support (SupportBatch23.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok34 (by rfl) (by rfl))⟩,
  ⟨6604, .support (SupportBatch23.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok34 (by rfl) (by rfl))⟩,
  ⟨6605, .support (SupportBatch23.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok34 (by rfl) (by rfl))⟩,
  ⟨6606, .support (SupportBatch23.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok35 (by rfl) (by rfl))⟩,
  ⟨6607, .support (SupportBatch23.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok35 (by rfl) (by rfl))⟩,
  ⟨6611, .support (SupportBatch23.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok36 (by rfl) (by rfl))⟩,
  ⟨6612, .support (SupportBatch23.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok36 (by rfl) (by rfl))⟩,
  ⟨6613, .support (SupportBatch23.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok36 (by rfl) (by rfl))⟩,
  ⟨6619, .support (SupportBatch23.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok38 (by rfl) (by rfl))⟩,
  ⟨6620, .support (SupportBatch23.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok38 (by rfl) (by rfl))⟩,
  ⟨6621, .support (SupportBatch23.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block99.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block99.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes99
