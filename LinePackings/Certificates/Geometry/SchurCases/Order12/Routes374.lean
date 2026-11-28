module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block374
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch74

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes374
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨20693, .support (SupportBatch74.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok2 (by rfl) (by rfl))⟩,
  ⟨20694, .support (SupportBatch74.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok2 (by rfl) (by rfl))⟩,
  ⟨20696, .support (SupportBatch74.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok3 (by rfl) (by rfl))⟩,
  ⟨20697, .support (SupportBatch74.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok3 (by rfl) (by rfl))⟩,
  ⟨20700, .support (SupportBatch74.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok3 (by rfl) (by rfl))⟩,
  ⟨20701, .support (SupportBatch74.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok3 (by rfl) (by rfl))⟩,
  ⟨20702, .support (SupportBatch74.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok4 (by rfl) (by rfl))⟩,
  ⟨20704, .support (SupportBatch74.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok4 (by rfl) (by rfl))⟩,
  ⟨20705, .support (SupportBatch74.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok4 (by rfl) (by rfl))⟩,
  ⟨20706, .support (SupportBatch74.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok4 (by rfl) (by rfl))⟩,
  ⟨20707, .support (SupportBatch74.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok5 (by rfl) (by rfl))⟩,
  ⟨20709, .support (SupportBatch74.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok5 (by rfl) (by rfl))⟩,
  ⟨20711, .support (SupportBatch74.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok5 (by rfl) (by rfl))⟩,
  ⟨20712, .support (SupportBatch74.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok5 (by rfl) (by rfl))⟩,
  ⟨20718, .support (SupportBatch74.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok6 (by rfl) (by rfl))⟩,
  ⟨20719, .support (SupportBatch74.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok6 (by rfl) (by rfl))⟩,
  ⟨20721, .support (SupportBatch74.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok6 (by rfl) (by rfl))⟩,
  ⟨20722, .support (SupportBatch74.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok6 (by rfl) (by rfl))⟩,
  ⟨20723, .support (SupportBatch74.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok7 (by rfl) (by rfl))⟩,
  ⟨20727, .support (SupportBatch74.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok7 (by rfl) (by rfl))⟩,
  ⟨20731, .support (SupportBatch74.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok7 (by rfl) (by rfl))⟩,
  ⟨20732, .support (SupportBatch74.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok7 (by rfl) (by rfl))⟩,
  ⟨20740, .support (SupportBatch74.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok8 (by rfl) (by rfl))⟩,
  ⟨20745, .support (SupportBatch74.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch74.ok8 (by rfl) (by rfl))⟩,
  ⟨20746, .support (SupportBatch74.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch74.ok8 (by rfl) (by rfl))⟩,
  ⟨20751, .support (SupportBatch74.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch74.ok8 (by rfl) (by rfl))⟩,
  ⟨20752, .support (SupportBatch74.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch74.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block374.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block374.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes374
