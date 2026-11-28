module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block463
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch91
public import LinePackings.Certificates.Cases.Order12.SupportBatch92

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes463
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨29200, .support (SupportBatch91.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok48 (by rfl) (by rfl))⟩,
  ⟨29204, .support (SupportBatch91.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok48 (by rfl) (by rfl))⟩,
  ⟨29215, .support (SupportBatch91.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok48 (by rfl) (by rfl))⟩,
  ⟨29233, .support (SupportBatch91.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok49 (by rfl) (by rfl))⟩,
  ⟨29261, .support (SupportBatch91.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok49 (by rfl) (by rfl))⟩,
  ⟨29332, .support (SupportBatch92.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok1 (by rfl) (by rfl))⟩,
  ⟨29333, .support (SupportBatch92.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok1 (by rfl) (by rfl))⟩,
  ⟨29336, .support (SupportBatch92.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok1 (by rfl) (by rfl))⟩,
  ⟨29359, .support (SupportBatch92.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok2 (by rfl) (by rfl))⟩,
  ⟨29383, .support (SupportBatch92.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok3 (by rfl) (by rfl))⟩,
  ⟨29398, .support (SupportBatch92.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok3 (by rfl) (by rfl))⟩,
  ⟨29400, .support (SupportBatch92.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok4 (by rfl) (by rfl))⟩,
  ⟨29408, .support (SupportBatch92.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok4 (by rfl) (by rfl))⟩,
  ⟨29420, .support (SupportBatch92.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok5 (by rfl) (by rfl))⟩,
  ⟨29439, .support (SupportBatch92.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok5 (by rfl) (by rfl))⟩,
  ⟨29441, .support (SupportBatch92.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok6 (by rfl) (by rfl))⟩,
  ⟨29460, .support (SupportBatch92.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok6 (by rfl) (by rfl))⟩,
  ⟨29471, .support (SupportBatch92.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok7 (by rfl) (by rfl))⟩,
  ⟨29488, .support (SupportBatch92.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok7 (by rfl) (by rfl))⟩,
  ⟨29489, .support (SupportBatch92.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok7 (by rfl) (by rfl))⟩,
  ⟨29492, .support (SupportBatch92.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok8 (by rfl) (by rfl))⟩,
  ⟨29498, .support (SupportBatch92.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok8 (by rfl) (by rfl))⟩,
  ⟨29500, .support (SupportBatch92.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok8 (by rfl) (by rfl))⟩,
  ⟨29502, .support (SupportBatch92.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok8 (by rfl) (by rfl))⟩,
  ⟨29503, .support (SupportBatch92.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block463.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block463.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes463
