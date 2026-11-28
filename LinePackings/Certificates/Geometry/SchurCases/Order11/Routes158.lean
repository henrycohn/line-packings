module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block158
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch46
public import LinePackings.Certificates.Cases.Order11.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes158
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨23245, .support (SupportBatch46.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok48 (by rfl) (by rfl))⟩,
  ⟨23246, .support (SupportBatch47.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok0 (by rfl) (by rfl))⟩,
  ⟨23247, .support (SupportBatch47.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok0 (by rfl) (by rfl))⟩,
  ⟨23249, .support (SupportBatch47.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok0 (by rfl) (by rfl))⟩,
  ⟨23250, .support (SupportBatch47.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok0 (by rfl) (by rfl))⟩,
  ⟨23266, .support (SupportBatch47.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok1 (by rfl) (by rfl))⟩,
  ⟨23267, .support (SupportBatch47.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok1 (by rfl) (by rfl))⟩,
  ⟨23268, .support (SupportBatch47.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok2 (by rfl) (by rfl))⟩,
  ⟨23269, .support (SupportBatch47.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok2 (by rfl) (by rfl))⟩,
  ⟨23270, .support (SupportBatch47.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok2 (by rfl) (by rfl))⟩,
  ⟨23271, .support (SupportBatch47.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok2 (by rfl) (by rfl))⟩,
  ⟨23272, .support (SupportBatch47.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok3 (by rfl) (by rfl))⟩,
  ⟨23273, .support (SupportBatch47.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok3 (by rfl) (by rfl))⟩,
  ⟨23274, .support (SupportBatch47.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok3 (by rfl) (by rfl))⟩,
  ⟨23275, .support (SupportBatch47.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok3 (by rfl) (by rfl))⟩,
  ⟨23276, .support (SupportBatch47.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok4 (by rfl) (by rfl))⟩,
  ⟨23277, .support (SupportBatch47.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok4 (by rfl) (by rfl))⟩,
  ⟨23279, .support (SupportBatch47.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok4 (by rfl) (by rfl))⟩,
  ⟨23280, .support (SupportBatch47.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok4 (by rfl) (by rfl))⟩,
  ⟨23281, .support (SupportBatch47.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok5 (by rfl) (by rfl))⟩,
  ⟨23282, .support (SupportBatch47.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok5 (by rfl) (by rfl))⟩,
  ⟨23283, .support (SupportBatch47.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok5 (by rfl) (by rfl))⟩,
  ⟨23284, .support (SupportBatch47.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok5 (by rfl) (by rfl))⟩,
  ⟨23285, .support (SupportBatch47.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok6 (by rfl) (by rfl))⟩,
  ⟨23286, .support (SupportBatch47.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok6 (by rfl) (by rfl))⟩,
  ⟨23287, .support (SupportBatch47.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok6 (by rfl) (by rfl))⟩,
  ⟨23288, .support (SupportBatch47.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok6 (by rfl) (by rfl))⟩,
  ⟨23289, .support (SupportBatch47.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok7 (by rfl) (by rfl))⟩,
  ⟨23291, .support (SupportBatch47.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok7 (by rfl) (by rfl))⟩,
  ⟨23293, .support (SupportBatch47.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok7 (by rfl) (by rfl))⟩,
  ⟨23296, .support (SupportBatch47.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok7 (by rfl) (by rfl))⟩,
  ⟨23299, .support (SupportBatch47.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok8 (by rfl) (by rfl))⟩,
  ⟨23300, .support (SupportBatch47.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok8 (by rfl) (by rfl))⟩,
  ⟨23320, .support (SupportBatch47.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok8 (by rfl) (by rfl))⟩,
  ⟨23326, .support (SupportBatch47.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok8 (by rfl) (by rfl))⟩,
  ⟨23331, .support (SupportBatch47.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok9 (by rfl) (by rfl))⟩,
  ⟨23338, .support (SupportBatch47.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok9 (by rfl) (by rfl))⟩,
  ⟨23347, .support (SupportBatch47.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block158.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block158.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes158
