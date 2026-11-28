module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block175
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes175
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10540, .support (SupportBatch38.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok18 (by rfl) (by rfl))⟩,
  ⟨10543, .support (SupportBatch38.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok19 (by rfl) (by rfl))⟩,
  ⟨10546, .support (SupportBatch38.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok20 (by rfl) (by rfl))⟩,
  ⟨10549, .support (SupportBatch38.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok20 (by rfl) (by rfl))⟩,
  ⟨10550, .support (SupportBatch38.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok20 (by rfl) (by rfl))⟩,
  ⟨10551, .support (SupportBatch38.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok20 (by rfl) (by rfl))⟩,
  ⟨10552, .support (SupportBatch38.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok21 (by rfl) (by rfl))⟩,
  ⟨10553, .support (SupportBatch38.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok21 (by rfl) (by rfl))⟩,
  ⟨10554, .support (SupportBatch38.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok21 (by rfl) (by rfl))⟩,
  ⟨10555, .support (SupportBatch38.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok21 (by rfl) (by rfl))⟩,
  ⟨10557, .positive (stress1Chunk_sound StressBatch2.ok7 10557 (by decide))⟩,
  ⟨10558, .support (SupportBatch38.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok22 (by rfl) (by rfl))⟩,
  ⟨10559, .support (SupportBatch38.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok22 (by rfl) (by rfl))⟩,
  ⟨10560, .support (SupportBatch38.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok22 (by rfl) (by rfl))⟩,
  ⟨10561, .support (SupportBatch38.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok22 (by rfl) (by rfl))⟩,
  ⟨10564, .support (SupportBatch38.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok23 (by rfl) (by rfl))⟩,
  ⟨10565, .support (SupportBatch38.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok23 (by rfl) (by rfl))⟩,
  ⟨10566, .support (SupportBatch38.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok24 (by rfl) (by rfl))⟩,
  ⟨10571, .support (SupportBatch38.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok24 (by rfl) (by rfl))⟩,
  ⟨10572, .support (SupportBatch38.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok25 (by rfl) (by rfl))⟩,
  ⟨10573, .support (SupportBatch38.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok25 (by rfl) (by rfl))⟩,
  ⟨10574, .support (SupportBatch38.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok25 (by rfl) (by rfl))⟩,
  ⟨10575, .positive (stress1Chunk_sound StressBatch2.ok7 10575 (by decide))⟩,
  ⟨10576, .support (SupportBatch38.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok25 (by rfl) (by rfl))⟩,
  ⟨10577, .support (SupportBatch38.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok26 (by rfl) (by rfl))⟩,
  ⟨10578, .support (SupportBatch38.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok26 (by rfl) (by rfl))⟩,
  ⟨10587, .support (SupportBatch38.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok28 (by rfl) (by rfl))⟩,
  ⟨10588, .positive (stress1Chunk_sound StressBatch2.ok7 10588 (by decide))⟩,
  ⟨10589, .support (SupportBatch38.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok28 (by rfl) (by rfl))⟩,
  ⟨10590, .support (SupportBatch38.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok29 (by rfl) (by rfl))⟩,
  ⟨10591, .support (SupportBatch38.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok29 (by rfl) (by rfl))⟩,
  ⟨10593, .support (SupportBatch38.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok29 (by rfl) (by rfl))⟩,
  ⟨10594, .support (SupportBatch38.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok29 (by rfl) (by rfl))⟩,
  ⟨10595, .support (SupportBatch38.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok30 (by rfl) (by rfl))⟩,
  ⟨10596, .support (SupportBatch38.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok30 (by rfl) (by rfl))⟩,
  ⟨10597, .support (SupportBatch38.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block175.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block175.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes175
