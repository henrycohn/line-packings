module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block179
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes179
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10738, .support (SupportBatch39.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok7 (by rfl) (by rfl))⟩,
  ⟨10739, .support (SupportBatch39.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok7 (by rfl) (by rfl))⟩,
  ⟨10740, .support (SupportBatch39.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok8 (by rfl) (by rfl))⟩,
  ⟨10741, .support (SupportBatch39.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok8 (by rfl) (by rfl))⟩,
  ⟨10742, .support (SupportBatch39.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok8 (by rfl) (by rfl))⟩,
  ⟨10743, .support (SupportBatch39.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok8 (by rfl) (by rfl))⟩,
  ⟨10744, .support (SupportBatch39.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok9 (by rfl) (by rfl))⟩,
  ⟨10745, .support (SupportBatch39.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok9 (by rfl) (by rfl))⟩,
  ⟨10748, .support (SupportBatch39.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok9 (by rfl) (by rfl))⟩,
  ⟨10749, .support (SupportBatch39.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok9 (by rfl) (by rfl))⟩,
  ⟨10750, .support (SupportBatch39.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok10 (by rfl) (by rfl))⟩,
  ⟨10751, .support (SupportBatch39.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok10 (by rfl) (by rfl))⟩,
  ⟨10752, .support (SupportBatch39.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok10 (by rfl) (by rfl))⟩,
  ⟨10753, .support (SupportBatch39.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok10 (by rfl) (by rfl))⟩,
  ⟨10754, .support (SupportBatch39.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok11 (by rfl) (by rfl))⟩,
  ⟨10755, .support (SupportBatch39.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok11 (by rfl) (by rfl))⟩,
  ⟨10756, .support (SupportBatch39.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok11 (by rfl) (by rfl))⟩,
  ⟨10757, .support (SupportBatch39.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok11 (by rfl) (by rfl))⟩,
  ⟨10758, .support (SupportBatch39.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok12 (by rfl) (by rfl))⟩,
  ⟨10759, .support (SupportBatch39.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok12 (by rfl) (by rfl))⟩,
  ⟨10760, .support (SupportBatch39.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok12 (by rfl) (by rfl))⟩,
  ⟨10761, .support (SupportBatch39.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok12 (by rfl) (by rfl))⟩,
  ⟨10762, .support (SupportBatch39.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok13 (by rfl) (by rfl))⟩,
  ⟨10770, .support (SupportBatch39.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok13 (by rfl) (by rfl))⟩,
  ⟨10774, .support (SupportBatch39.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok13 (by rfl) (by rfl))⟩,
  ⟨10775, .support (SupportBatch39.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok13 (by rfl) (by rfl))⟩,
  ⟨10776, .support (SupportBatch39.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok14 (by rfl) (by rfl))⟩,
  ⟨10777, .support (SupportBatch39.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok14 (by rfl) (by rfl))⟩,
  ⟨10778, .support (SupportBatch39.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok14 (by rfl) (by rfl))⟩,
  ⟨10779, .support (SupportBatch39.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok14 (by rfl) (by rfl))⟩,
  ⟨10780, .support (SupportBatch39.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok15 (by rfl) (by rfl))⟩,
  ⟨10781, .support (SupportBatch39.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok15 (by rfl) (by rfl))⟩,
  ⟨10783, .support (SupportBatch39.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok15 (by rfl) (by rfl))⟩,
  ⟨10784, .support (SupportBatch39.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block179.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block179.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes179
