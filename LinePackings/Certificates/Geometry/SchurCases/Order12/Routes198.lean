module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block198
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes198
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11735, .support (SupportBatch43.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok1 (by rfl) (by rfl))⟩,
  ⟨11736, .support (SupportBatch43.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok1 (by rfl) (by rfl))⟩,
  ⟨11737, .support (SupportBatch43.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok2 (by rfl) (by rfl))⟩,
  ⟨11738, .support (SupportBatch43.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok2 (by rfl) (by rfl))⟩,
  ⟨11739, .support (SupportBatch43.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok2 (by rfl) (by rfl))⟩,
  ⟨11740, .support (SupportBatch43.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok2 (by rfl) (by rfl))⟩,
  ⟨11741, .support (SupportBatch43.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok3 (by rfl) (by rfl))⟩,
  ⟨11742, .support (SupportBatch43.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok3 (by rfl) (by rfl))⟩,
  ⟨11743, .support (SupportBatch43.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok3 (by rfl) (by rfl))⟩,
  ⟨11744, .support (SupportBatch43.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok3 (by rfl) (by rfl))⟩,
  ⟨11747, .support (SupportBatch43.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok4 (by rfl) (by rfl))⟩,
  ⟨11748, .support (SupportBatch43.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok4 (by rfl) (by rfl))⟩,
  ⟨11750, .support (SupportBatch43.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok4 (by rfl) (by rfl))⟩,
  ⟨11751, .support (SupportBatch43.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok4 (by rfl) (by rfl))⟩,
  ⟨11753, .support (SupportBatch43.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok5 (by rfl) (by rfl))⟩,
  ⟨11754, .support (SupportBatch43.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok5 (by rfl) (by rfl))⟩,
  ⟨11755, .support (SupportBatch43.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok5 (by rfl) (by rfl))⟩,
  ⟨11757, .support (SupportBatch43.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok5 (by rfl) (by rfl))⟩,
  ⟨11759, .support (SupportBatch43.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok6 (by rfl) (by rfl))⟩,
  ⟨11760, .support (SupportBatch43.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok6 (by rfl) (by rfl))⟩,
  ⟨11761, .support (SupportBatch43.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok6 (by rfl) (by rfl))⟩,
  ⟨11762, .support (SupportBatch43.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok6 (by rfl) (by rfl))⟩,
  ⟨11763, .support (SupportBatch43.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok7 (by rfl) (by rfl))⟩,
  ⟨11764, .positive (stress1Chunk_sound StressBatch2.ok9 11764 (by decide))⟩,
  ⟨11765, .support (SupportBatch43.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok7 (by rfl) (by rfl))⟩,
  ⟨11766, .support (SupportBatch43.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok7 (by rfl) (by rfl))⟩,
  ⟨11767, .support (SupportBatch43.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok7 (by rfl) (by rfl))⟩,
  ⟨11768, .support (SupportBatch43.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok8 (by rfl) (by rfl))⟩,
  ⟨11769, .support (SupportBatch43.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok8 (by rfl) (by rfl))⟩,
  ⟨11770, .support (SupportBatch43.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok8 (by rfl) (by rfl))⟩,
  ⟨11771, .support (SupportBatch43.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok8 (by rfl) (by rfl))⟩,
  ⟨11772, .support (SupportBatch43.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok9 (by rfl) (by rfl))⟩,
  ⟨11774, .support (SupportBatch43.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block198.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block198.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes198
