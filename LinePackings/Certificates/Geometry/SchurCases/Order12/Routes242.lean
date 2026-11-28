module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block242
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch50
public import LinePackings.Certificates.Cases.Order12.SupportBatch51

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes242
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13775, .support (SupportBatch50.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok49 (by rfl) (by rfl))⟩,
  ⟨13776, .support (SupportBatch51.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok0 (by rfl) (by rfl))⟩,
  ⟨13780, .support (SupportBatch51.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok1 (by rfl) (by rfl))⟩,
  ⟨13781, .support (SupportBatch51.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok1 (by rfl) (by rfl))⟩,
  ⟨13782, .support (SupportBatch51.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok1 (by rfl) (by rfl))⟩,
  ⟨13784, .support (SupportBatch51.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok1 (by rfl) (by rfl))⟩,
  ⟨13785, .support (SupportBatch51.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok2 (by rfl) (by rfl))⟩,
  ⟨13788, .support (SupportBatch51.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok2 (by rfl) (by rfl))⟩,
  ⟨13789, .support (SupportBatch51.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok2 (by rfl) (by rfl))⟩,
  ⟨13791, .support (SupportBatch51.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok2 (by rfl) (by rfl))⟩,
  ⟨13792, .support (SupportBatch51.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok3 (by rfl) (by rfl))⟩,
  ⟨13797, .support (SupportBatch51.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok3 (by rfl) (by rfl))⟩,
  ⟨13798, .support (SupportBatch51.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok3 (by rfl) (by rfl))⟩,
  ⟨13799, .support (SupportBatch51.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok3 (by rfl) (by rfl))⟩,
  ⟨13801, .support (SupportBatch51.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok4 (by rfl) (by rfl))⟩,
  ⟨13803, .support (SupportBatch51.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok4 (by rfl) (by rfl))⟩,
  ⟨13806, .support (SupportBatch51.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok4 (by rfl) (by rfl))⟩,
  ⟨13810, .support (SupportBatch51.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok4 (by rfl) (by rfl))⟩,
  ⟨13811, .support (SupportBatch51.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok5 (by rfl) (by rfl))⟩,
  ⟨13813, .support (SupportBatch51.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok5 (by rfl) (by rfl))⟩,
  ⟨13817, .support (SupportBatch51.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok5 (by rfl) (by rfl))⟩,
  ⟨13819, .support (SupportBatch51.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok5 (by rfl) (by rfl))⟩,
  ⟨13820, .support (SupportBatch51.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok6 (by rfl) (by rfl))⟩,
  ⟨13822, .support (SupportBatch51.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok6 (by rfl) (by rfl))⟩,
  ⟨13826, .support (SupportBatch51.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok6 (by rfl) (by rfl))⟩,
  ⟨13828, .support (SupportBatch51.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok6 (by rfl) (by rfl))⟩,
  ⟨13832, .support (SupportBatch51.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok7 (by rfl) (by rfl))⟩,
  ⟨13833, .support (SupportBatch51.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok7 (by rfl) (by rfl))⟩,
  ⟨13835, .support (SupportBatch51.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok7 (by rfl) (by rfl))⟩,
  ⟨13837, .support (SupportBatch51.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block242.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block242.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes242
