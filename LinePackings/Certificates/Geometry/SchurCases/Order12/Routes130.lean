module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block130
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch30
public import LinePackings.Certificates.Cases.Order12.SupportBatch31

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes130
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8722, .support (SupportBatch30.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok47 (by rfl) (by rfl))⟩,
  ⟨8723, .support (SupportBatch30.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok47 (by rfl) (by rfl))⟩,
  ⟨8724, .positive (stress1Chunk_sound StressBatch2.ok4 8724 (by decide))⟩,
  ⟨8725, .support (SupportBatch30.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok48 (by rfl) (by rfl))⟩,
  ⟨8726, .support (SupportBatch30.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok48 (by rfl) (by rfl))⟩,
  ⟨8727, .support (SupportBatch30.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok48 (by rfl) (by rfl))⟩,
  ⟨8728, .positive (stress1Chunk_sound StressBatch2.ok4 8728 (by decide))⟩,
  ⟨8729, .support (SupportBatch30.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok48 (by rfl) (by rfl))⟩,
  ⟨8730, .support (SupportBatch30.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok49 (by rfl) (by rfl))⟩,
  ⟨8733, .support (SupportBatch30.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok49 (by rfl) (by rfl))⟩,
  ⟨8734, .support (SupportBatch30.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok49 (by rfl) (by rfl))⟩,
  ⟨8735, .support (SupportBatch30.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok49 (by rfl) (by rfl))⟩,
  ⟨8736, .support (SupportBatch31.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok0 (by rfl) (by rfl))⟩,
  ⟨8737, .support (SupportBatch31.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok0 (by rfl) (by rfl))⟩,
  ⟨8738, .support (SupportBatch31.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok0 (by rfl) (by rfl))⟩,
  ⟨8739, .support (SupportBatch31.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok0 (by rfl) (by rfl))⟩,
  ⟨8740, .support (SupportBatch31.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok1 (by rfl) (by rfl))⟩,
  ⟨8741, .support (SupportBatch31.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok1 (by rfl) (by rfl))⟩,
  ⟨8742, .support (SupportBatch31.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok1 (by rfl) (by rfl))⟩,
  ⟨8743, .support (SupportBatch31.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok1 (by rfl) (by rfl))⟩,
  ⟨8744, .support (SupportBatch31.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok2 (by rfl) (by rfl))⟩,
  ⟨8745, .positive (stress1Chunk_sound StressBatch2.ok4 8745 (by decide))⟩,
  ⟨8746, .positive (stress1Chunk_sound StressBatch2.ok5 8746 (by decide))⟩,
  ⟨8747, .support (SupportBatch31.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok2 (by rfl) (by rfl))⟩,
  ⟨8748, .support (SupportBatch31.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok2 (by rfl) (by rfl))⟩,
  ⟨8749, .support (SupportBatch31.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok2 (by rfl) (by rfl))⟩,
  ⟨8750, .support (SupportBatch31.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok3 (by rfl) (by rfl))⟩,
  ⟨8751, .support (SupportBatch31.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok3 (by rfl) (by rfl))⟩,
  ⟨8752, .support (SupportBatch31.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok3 (by rfl) (by rfl))⟩,
  ⟨8753, .support (SupportBatch31.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok3 (by rfl) (by rfl))⟩,
  ⟨8754, .support (SupportBatch31.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok4 (by rfl) (by rfl))⟩,
  ⟨8755, .support (SupportBatch31.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok4 (by rfl) (by rfl))⟩,
  ⟨8756, .support (SupportBatch31.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok4 (by rfl) (by rfl))⟩,
  ⟨8757, .support (SupportBatch31.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok4 (by rfl) (by rfl))⟩,
  ⟨8758, .support (SupportBatch31.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok5 (by rfl) (by rfl))⟩,
  ⟨8760, .support (SupportBatch31.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok5 (by rfl) (by rfl))⟩,
  ⟨8761, .support (SupportBatch31.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok5 (by rfl) (by rfl))⟩,
  ⟨8762, .support (SupportBatch31.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok5 (by rfl) (by rfl))⟩,
  ⟨8763, .support (SupportBatch31.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok6 (by rfl) (by rfl))⟩,
  ⟨8764, .positive (stress1Chunk_sound StressBatch2.ok5 8764 (by decide))⟩,
  ⟨8765, .support (SupportBatch31.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok6 (by rfl) (by rfl))⟩,
  ⟨8766, .support (SupportBatch31.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok6 (by rfl) (by rfl))⟩,
  ⟨8767, .support (SupportBatch31.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok6 (by rfl) (by rfl))⟩,
  ⟨8768, .positive (stress1Chunk_sound StressBatch2.ok5 8768 (by decide))⟩,
  ⟨8769, .support (SupportBatch31.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok7 (by rfl) (by rfl))⟩,
  ⟨8770, .support (SupportBatch31.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok7 (by rfl) (by rfl))⟩,
  ⟨8771, .support (SupportBatch31.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok7 (by rfl) (by rfl))⟩,
  ⟨8772, .support (SupportBatch31.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block130.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block130.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes130
