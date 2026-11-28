module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block178
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch38
public import LinePackings.Certificates.Cases.Order12.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes178
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10694, .support (SupportBatch38.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok48 (by rfl) (by rfl))⟩,
  ⟨10698, .support (SupportBatch38.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok49 (by rfl) (by rfl))⟩,
  ⟨10700, .support (SupportBatch38.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok49 (by rfl) (by rfl))⟩,
  ⟨10701, .support (SupportBatch38.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok49 (by rfl) (by rfl))⟩,
  ⟨10703, .support (SupportBatch39.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok0 (by rfl) (by rfl))⟩,
  ⟨10705, .support (SupportBatch39.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok0 (by rfl) (by rfl))⟩,
  ⟨10710, .support (SupportBatch39.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok1 (by rfl) (by rfl))⟩,
  ⟨10712, .support (SupportBatch39.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok1 (by rfl) (by rfl))⟩,
  ⟨10713, .support (SupportBatch39.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok1 (by rfl) (by rfl))⟩,
  ⟨10714, .support (SupportBatch39.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok2 (by rfl) (by rfl))⟩,
  ⟨10715, .support (SupportBatch39.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok2 (by rfl) (by rfl))⟩,
  ⟨10716, .support (SupportBatch39.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok2 (by rfl) (by rfl))⟩,
  ⟨10717, .support (SupportBatch39.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok2 (by rfl) (by rfl))⟩,
  ⟨10718, .support (SupportBatch39.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok3 (by rfl) (by rfl))⟩,
  ⟨10719, .positive (stress1Chunk_sound StressBatch2.ok7 10719 (by decide))⟩,
  ⟨10720, .support (SupportBatch39.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok3 (by rfl) (by rfl))⟩,
  ⟨10721, .support (SupportBatch39.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok3 (by rfl) (by rfl))⟩,
  ⟨10722, .support (SupportBatch39.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok3 (by rfl) (by rfl))⟩,
  ⟨10723, .support (SupportBatch39.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok4 (by rfl) (by rfl))⟩,
  ⟨10724, .support (SupportBatch39.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok4 (by rfl) (by rfl))⟩,
  ⟨10725, .support (SupportBatch39.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok4 (by rfl) (by rfl))⟩,
  ⟨10726, .support (SupportBatch39.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok4 (by rfl) (by rfl))⟩,
  ⟨10727, .support (SupportBatch39.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok5 (by rfl) (by rfl))⟩,
  ⟨10728, .support (SupportBatch39.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok5 (by rfl) (by rfl))⟩,
  ⟨10729, .support (SupportBatch39.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok5 (by rfl) (by rfl))⟩,
  ⟨10733, .support (SupportBatch39.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok6 (by rfl) (by rfl))⟩,
  ⟨10734, .support (SupportBatch39.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok6 (by rfl) (by rfl))⟩,
  ⟨10735, .support (SupportBatch39.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok6 (by rfl) (by rfl))⟩,
  ⟨10736, .support (SupportBatch39.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok7 (by rfl) (by rfl))⟩,
  ⟨10737, .support (SupportBatch39.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block178.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block178.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes178
