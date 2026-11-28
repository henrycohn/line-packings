module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block155
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch34
public import LinePackings.Certificates.Cases.Order12.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes155
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9707, .support (SupportBatch34.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok45 (by rfl) (by rfl))⟩,
  ⟨9708, .support (SupportBatch34.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok45 (by rfl) (by rfl))⟩,
  ⟨9709, .support (SupportBatch34.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok45 (by rfl) (by rfl))⟩,
  ⟨9710, .support (SupportBatch34.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok45 (by rfl) (by rfl))⟩,
  ⟨9711, .support (SupportBatch34.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok46 (by rfl) (by rfl))⟩,
  ⟨9713, .support (SupportBatch35.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok0 (by rfl) (by rfl))⟩,
  ⟨9714, .support (SupportBatch35.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok0 (by rfl) (by rfl))⟩,
  ⟨9715, .support (SupportBatch35.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok0 (by rfl) (by rfl))⟩,
  ⟨9716, .support (SupportBatch35.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok0 (by rfl) (by rfl))⟩,
  ⟨9717, .support (SupportBatch35.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok1 (by rfl) (by rfl))⟩,
  ⟨9719, .support (SupportBatch35.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok1 (by rfl) (by rfl))⟩,
  ⟨9720, .support (SupportBatch35.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok1 (by rfl) (by rfl))⟩,
  ⟨9723, .support (SupportBatch35.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok2 (by rfl) (by rfl))⟩,
  ⟨9727, .support (SupportBatch35.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok2 (by rfl) (by rfl))⟩,
  ⟨9729, .support (SupportBatch35.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok2 (by rfl) (by rfl))⟩,
  ⟨9730, .support (SupportBatch35.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok2 (by rfl) (by rfl))⟩,
  ⟨9731, .support (SupportBatch35.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok3 (by rfl) (by rfl))⟩,
  ⟨9732, .support (SupportBatch35.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok3 (by rfl) (by rfl))⟩,
  ⟨9733, .support (SupportBatch35.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok3 (by rfl) (by rfl))⟩,
  ⟨9735, .support (SupportBatch35.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok3 (by rfl) (by rfl))⟩,
  ⟨9737, .support (SupportBatch35.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok4 (by rfl) (by rfl))⟩,
  ⟨9738, .support (SupportBatch35.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok4 (by rfl) (by rfl))⟩,
  ⟨9739, .support (SupportBatch35.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok4 (by rfl) (by rfl))⟩,
  ⟨9750, .support (SupportBatch35.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok5 (by rfl) (by rfl))⟩,
  ⟨9751, .support (SupportBatch35.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok5 (by rfl) (by rfl))⟩,
  ⟨9752, .support (SupportBatch35.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok5 (by rfl) (by rfl))⟩,
  ⟨9753, .support (SupportBatch35.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok6 (by rfl) (by rfl))⟩,
  ⟨9754, .support (SupportBatch35.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok6 (by rfl) (by rfl))⟩,
  ⟨9755, .support (SupportBatch35.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok6 (by rfl) (by rfl))⟩,
  ⟨9756, .support (SupportBatch35.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok6 (by rfl) (by rfl))⟩,
  ⟨9757, .support (SupportBatch35.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok7 (by rfl) (by rfl))⟩,
  ⟨9758, .support (SupportBatch35.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok7 (by rfl) (by rfl))⟩,
  ⟨9759, .support (SupportBatch35.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok7 (by rfl) (by rfl))⟩,
  ⟨9762, .support (SupportBatch35.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok8 (by rfl) (by rfl))⟩,
  ⟨9765, .support (SupportBatch35.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok8 (by rfl) (by rfl))⟩,
  ⟨9767, .support (SupportBatch35.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok8 (by rfl) (by rfl))⟩,
  ⟨9771, .support (SupportBatch35.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block155.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block155.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes155
