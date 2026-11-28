module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block461
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch91

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes461
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨28575, .support (SupportBatch91.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok25 (by rfl) (by rfl))⟩,
  ⟨28577, .support (SupportBatch91.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok25 (by rfl) (by rfl))⟩,
  ⟨28580, .support (SupportBatch91.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok26 (by rfl) (by rfl))⟩,
  ⟨28584, .support (SupportBatch91.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok26 (by rfl) (by rfl))⟩,
  ⟨28587, .support (SupportBatch91.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok26 (by rfl) (by rfl))⟩,
  ⟨28621, .support (SupportBatch91.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok27 (by rfl) (by rfl))⟩,
  ⟨28623, .support (SupportBatch91.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok27 (by rfl) (by rfl))⟩,
  ⟨28628, .support (SupportBatch91.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok27 (by rfl) (by rfl))⟩,
  ⟨28629, .support (SupportBatch91.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok27 (by rfl) (by rfl))⟩,
  ⟨28631, .support (SupportBatch91.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok28 (by rfl) (by rfl))⟩,
  ⟨28637, .support (SupportBatch91.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok28 (by rfl) (by rfl))⟩,
  ⟨28643, .support (SupportBatch91.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok29 (by rfl) (by rfl))⟩,
  ⟨28645, .support (SupportBatch91.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok29 (by rfl) (by rfl))⟩,
  ⟨28647, .support (SupportBatch91.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok30 (by rfl) (by rfl))⟩,
  ⟨28648, .support (SupportBatch91.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok30 (by rfl) (by rfl))⟩,
  ⟨28677, .support (SupportBatch91.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok31 (by rfl) (by rfl))⟩,
  ⟨28732, .support (SupportBatch91.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok34 (by rfl) (by rfl))⟩,
  ⟨28733, .support (SupportBatch91.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok34 (by rfl) (by rfl))⟩,
  ⟨28734, .support (SupportBatch91.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok34 (by rfl) (by rfl))⟩,
  ⟨28738, .support (SupportBatch91.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok35 (by rfl) (by rfl))⟩,
  ⟨28741, .support (SupportBatch91.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok35 (by rfl) (by rfl))⟩,
  ⟨28758, .support (SupportBatch91.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok36 (by rfl) (by rfl))⟩,
  ⟨28759, .support (SupportBatch91.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok36 (by rfl) (by rfl))⟩,
  ⟨28768, .support (SupportBatch91.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok36 (by rfl) (by rfl))⟩,
  ⟨28779, .support (SupportBatch91.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok37 (by rfl) (by rfl))⟩,
  ⟨28783, .support (SupportBatch91.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok37 (by rfl) (by rfl))⟩,
  ⟨28820, .support (SupportBatch91.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok38 (by rfl) (by rfl))⟩,
  ⟨28834, .support (SupportBatch91.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block461.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block461.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes461
