module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block228
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes228
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13003, .support (SupportBatch48.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok22 (by rfl) (by rfl))⟩,
  ⟨13004, .support (SupportBatch48.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok22 (by rfl) (by rfl))⟩,
  ⟨13005, .support (SupportBatch48.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok22 (by rfl) (by rfl))⟩,
  ⟨13007, .support (SupportBatch48.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok22 (by rfl) (by rfl))⟩,
  ⟨13008, .support (SupportBatch48.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok23 (by rfl) (by rfl))⟩,
  ⟨13009, .support (SupportBatch48.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok23 (by rfl) (by rfl))⟩,
  ⟨13011, .support (SupportBatch48.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok23 (by rfl) (by rfl))⟩,
  ⟨13012, .support (SupportBatch48.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok23 (by rfl) (by rfl))⟩,
  ⟨13013, .support (SupportBatch48.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok24 (by rfl) (by rfl))⟩,
  ⟨13018, .support (SupportBatch48.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok24 (by rfl) (by rfl))⟩,
  ⟨13020, .support (SupportBatch48.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok24 (by rfl) (by rfl))⟩,
  ⟨13021, .support (SupportBatch48.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok24 (by rfl) (by rfl))⟩,
  ⟨13025, .support (SupportBatch48.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok25 (by rfl) (by rfl))⟩,
  ⟨13027, .support (SupportBatch48.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok25 (by rfl) (by rfl))⟩,
  ⟨13028, .support (SupportBatch48.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok25 (by rfl) (by rfl))⟩,
  ⟨13030, .support (SupportBatch48.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok25 (by rfl) (by rfl))⟩,
  ⟨13031, .support (SupportBatch48.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok26 (by rfl) (by rfl))⟩,
  ⟨13032, .support (SupportBatch48.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok26 (by rfl) (by rfl))⟩,
  ⟨13033, .support (SupportBatch48.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok26 (by rfl) (by rfl))⟩,
  ⟨13034, .support (SupportBatch48.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok26 (by rfl) (by rfl))⟩,
  ⟨13035, .support (SupportBatch48.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok27 (by rfl) (by rfl))⟩,
  ⟨13036, .support (SupportBatch48.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok27 (by rfl) (by rfl))⟩,
  ⟨13037, .support (SupportBatch48.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok27 (by rfl) (by rfl))⟩,
  ⟨13039, .support (SupportBatch48.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok27 (by rfl) (by rfl))⟩,
  ⟨13040, .support (SupportBatch48.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok28 (by rfl) (by rfl))⟩,
  ⟨13041, .support (SupportBatch48.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok28 (by rfl) (by rfl))⟩,
  ⟨13043, .positive (stress1Chunk_sound StressBatch2.ok12 13043 (by decide))⟩,
  ⟨13044, .support (SupportBatch48.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok28 (by rfl) (by rfl))⟩,
  ⟨13045, .support (SupportBatch48.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block228.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block228.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes228
