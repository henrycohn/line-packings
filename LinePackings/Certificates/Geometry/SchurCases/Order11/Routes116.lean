module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block116
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes116
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16585, .support (SupportBatch36.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok20 (by rfl) (by rfl))⟩,
  ⟨16586, .support (SupportBatch36.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok20 (by rfl) (by rfl))⟩,
  ⟨16587, .support (SupportBatch36.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok20 (by rfl) (by rfl))⟩,
  ⟨16588, .support (SupportBatch36.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok20 (by rfl) (by rfl))⟩,
  ⟨16590, .support (SupportBatch36.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok21 (by rfl) (by rfl))⟩,
  ⟨16591, .support (SupportBatch36.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok21 (by rfl) (by rfl))⟩,
  ⟨16592, .support (SupportBatch36.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok21 (by rfl) (by rfl))⟩,
  ⟨16593, .support (SupportBatch36.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok21 (by rfl) (by rfl))⟩,
  ⟨16594, .support (SupportBatch36.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok22 (by rfl) (by rfl))⟩,
  ⟨16596, .support (SupportBatch36.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok22 (by rfl) (by rfl))⟩,
  ⟨16598, .support (SupportBatch36.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok22 (by rfl) (by rfl))⟩,
  ⟨16599, .support (SupportBatch36.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok22 (by rfl) (by rfl))⟩,
  ⟨16600, .support (SupportBatch36.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok23 (by rfl) (by rfl))⟩,
  ⟨16602, .support (SupportBatch36.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok23 (by rfl) (by rfl))⟩,
  ⟨16603, .support (SupportBatch36.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok23 (by rfl) (by rfl))⟩,
  ⟨16604, .support (SupportBatch36.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok23 (by rfl) (by rfl))⟩,
  ⟨16606, .support (SupportBatch36.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok24 (by rfl) (by rfl))⟩,
  ⟨16609, .positive (stress1Chunk_sound StressBatch2.ok4 16609 (by decide))⟩,
  ⟨16610, .support (SupportBatch36.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok24 (by rfl) (by rfl))⟩,
  ⟨16611, .support (SupportBatch36.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok24 (by rfl) (by rfl))⟩,
  ⟨16612, .support (SupportBatch36.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok24 (by rfl) (by rfl))⟩,
  ⟨16613, .support (SupportBatch36.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok25 (by rfl) (by rfl))⟩,
  ⟨16615, .support (SupportBatch36.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok25 (by rfl) (by rfl))⟩,
  ⟨16616, .support (SupportBatch36.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok25 (by rfl) (by rfl))⟩,
  ⟨16617, .support (SupportBatch36.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok25 (by rfl) (by rfl))⟩,
  ⟨16620, .support (SupportBatch36.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok26 (by rfl) (by rfl))⟩,
  ⟨16622, .positive (stress1Chunk_sound StressBatch2.ok5 16622 (by decide))⟩,
  ⟨16623, .support (SupportBatch36.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok26 (by rfl) (by rfl))⟩,
  ⟨16625, .support (SupportBatch36.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok26 (by rfl) (by rfl))⟩,
  ⟨16630, .support (SupportBatch36.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok26 (by rfl) (by rfl))⟩,
  ⟨16632, .support (SupportBatch36.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok27 (by rfl) (by rfl))⟩,
  ⟨16637, .support (SupportBatch36.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok27 (by rfl) (by rfl))⟩,
  ⟨16639, .support (SupportBatch36.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok27 (by rfl) (by rfl))⟩,
  ⟨16642, .support (SupportBatch36.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok27 (by rfl) (by rfl))⟩,
  ⟨16644, .support (SupportBatch36.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok28 (by rfl) (by rfl))⟩,
  ⟨16646, .support (SupportBatch36.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok28 (by rfl) (by rfl))⟩,
  ⟨16648, .support (SupportBatch36.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok28 (by rfl) (by rfl))⟩,
  ⟨16649, .support (SupportBatch36.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok28 (by rfl) (by rfl))⟩,
  ⟨16650, .support (SupportBatch36.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok29 (by rfl) (by rfl))⟩,
  ⟨16652, .support (SupportBatch36.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok29 (by rfl) (by rfl))⟩,
  ⟨16653, .support (SupportBatch36.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok29 (by rfl) (by rfl))⟩,
  ⟨16654, .support (SupportBatch36.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok29 (by rfl) (by rfl))⟩,
  ⟨16655, .support (SupportBatch36.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok30 (by rfl) (by rfl))⟩,
  ⟨16657, .support (SupportBatch36.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok30 (by rfl) (by rfl))⟩,
  ⟨16658, .support (SupportBatch36.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok30 (by rfl) (by rfl))⟩,
  ⟨16659, .support (SupportBatch36.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok30 (by rfl) (by rfl))⟩,
  ⟨16660, .support (SupportBatch36.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok31 (by rfl) (by rfl))⟩,
  ⟨16662, .support (SupportBatch36.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok31 (by rfl) (by rfl))⟩,
  ⟨16675, .support (SupportBatch36.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok31 (by rfl) (by rfl))⟩,
  ⟨16676, .support (SupportBatch36.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok32 (by rfl) (by rfl))⟩,
  ⟨16677, .support (SupportBatch36.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok32 (by rfl) (by rfl))⟩,
  ⟨16679, .support (SupportBatch36.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok32 (by rfl) (by rfl))⟩,
  ⟨16680, .support (SupportBatch36.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok32 (by rfl) (by rfl))⟩,
  ⟨16681, .support (SupportBatch36.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok33 (by rfl) (by rfl))⟩,
  ⟨16682, .support (SupportBatch36.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block116.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block116.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes116
