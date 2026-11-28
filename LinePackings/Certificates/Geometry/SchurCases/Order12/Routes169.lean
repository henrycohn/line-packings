module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block169
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes169
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10317, .support (SupportBatch37.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok20 (by rfl) (by rfl))⟩,
  ⟨10318, .support (SupportBatch37.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok20 (by rfl) (by rfl))⟩,
  ⟨10319, .support (SupportBatch37.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok20 (by rfl) (by rfl))⟩,
  ⟨10320, .positive (stress1Chunk_sound StressBatch2.ok7 10320 (by decide))⟩,
  ⟨10321, .support (SupportBatch37.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok20 (by rfl) (by rfl))⟩,
  ⟨10322, .support (SupportBatch37.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok21 (by rfl) (by rfl))⟩,
  ⟨10323, .support (SupportBatch37.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok21 (by rfl) (by rfl))⟩,
  ⟨10324, .support (SupportBatch37.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok21 (by rfl) (by rfl))⟩,
  ⟨10325, .support (SupportBatch37.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok21 (by rfl) (by rfl))⟩,
  ⟨10326, .support (SupportBatch37.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok22 (by rfl) (by rfl))⟩,
  ⟨10327, .support (SupportBatch37.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok22 (by rfl) (by rfl))⟩,
  ⟨10328, .support (SupportBatch37.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok22 (by rfl) (by rfl))⟩,
  ⟨10329, .support (SupportBatch37.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok22 (by rfl) (by rfl))⟩,
  ⟨10330, .support (SupportBatch37.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok23 (by rfl) (by rfl))⟩,
  ⟨10332, .support (SupportBatch37.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok23 (by rfl) (by rfl))⟩,
  ⟨10334, .support (SupportBatch37.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok23 (by rfl) (by rfl))⟩,
  ⟨10335, .support (SupportBatch37.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok23 (by rfl) (by rfl))⟩,
  ⟨10337, .support (SupportBatch37.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok24 (by rfl) (by rfl))⟩,
  ⟨10338, .support (SupportBatch37.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok24 (by rfl) (by rfl))⟩,
  ⟨10339, .support (SupportBatch37.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok24 (by rfl) (by rfl))⟩,
  ⟨10340, .support (SupportBatch37.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok24 (by rfl) (by rfl))⟩,
  ⟨10341, .support (SupportBatch37.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok25 (by rfl) (by rfl))⟩,
  ⟨10342, .support (SupportBatch37.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok25 (by rfl) (by rfl))⟩,
  ⟨10343, .support (SupportBatch37.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok25 (by rfl) (by rfl))⟩,
  ⟨10344, .support (SupportBatch37.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok25 (by rfl) (by rfl))⟩,
  ⟨10345, .support (SupportBatch37.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok26 (by rfl) (by rfl))⟩,
  ⟨10346, .support (SupportBatch37.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok26 (by rfl) (by rfl))⟩,
  ⟨10347, .support (SupportBatch37.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok26 (by rfl) (by rfl))⟩,
  ⟨10348, .support (SupportBatch37.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok26 (by rfl) (by rfl))⟩,
  ⟨10349, .positive (stress1Chunk_sound StressBatch2.ok7 10349 (by decide))⟩,
  ⟨10350, .support (SupportBatch37.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok27 (by rfl) (by rfl))⟩,
  ⟨10351, .support (SupportBatch37.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block169.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block169.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes169
