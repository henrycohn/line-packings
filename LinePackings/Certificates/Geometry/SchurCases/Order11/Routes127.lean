module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block127
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes127
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17446, .support (SupportBatch39.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok17 (by rfl) (by rfl))⟩,
  ⟨17447, .support (SupportBatch39.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok17 (by rfl) (by rfl))⟩,
  ⟨17448, .support (SupportBatch39.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok18 (by rfl) (by rfl))⟩,
  ⟨17449, .support (SupportBatch39.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok18 (by rfl) (by rfl))⟩,
  ⟨17450, .support (SupportBatch39.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok18 (by rfl) (by rfl))⟩,
  ⟨17451, .support (SupportBatch39.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok18 (by rfl) (by rfl))⟩,
  ⟨17452, .support (SupportBatch39.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok19 (by rfl) (by rfl))⟩,
  ⟨17453, .support (SupportBatch39.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok19 (by rfl) (by rfl))⟩,
  ⟨17454, .support (SupportBatch39.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok19 (by rfl) (by rfl))⟩,
  ⟨17455, .support (SupportBatch39.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok19 (by rfl) (by rfl))⟩,
  ⟨17456, .support (SupportBatch39.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok20 (by rfl) (by rfl))⟩,
  ⟨17457, .positive (stress1Chunk_sound StressBatch2.ok5 17457 (by decide))⟩,
  ⟨17458, .support (SupportBatch39.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok20 (by rfl) (by rfl))⟩,
  ⟨17459, .support (SupportBatch39.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok20 (by rfl) (by rfl))⟩,
  ⟨17460, .support (SupportBatch39.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok20 (by rfl) (by rfl))⟩,
  ⟨17461, .support (SupportBatch39.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok21 (by rfl) (by rfl))⟩,
  ⟨17462, .support (SupportBatch39.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok21 (by rfl) (by rfl))⟩,
  ⟨17464, .support (SupportBatch39.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok21 (by rfl) (by rfl))⟩,
  ⟨17465, .support (SupportBatch39.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok21 (by rfl) (by rfl))⟩,
  ⟨17466, .support (SupportBatch39.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok22 (by rfl) (by rfl))⟩,
  ⟨17467, .support (SupportBatch39.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok22 (by rfl) (by rfl))⟩,
  ⟨17468, .support (SupportBatch39.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok22 (by rfl) (by rfl))⟩,
  ⟨17469, .support (SupportBatch39.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok22 (by rfl) (by rfl))⟩,
  ⟨17473, .support (SupportBatch39.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok23 (by rfl) (by rfl))⟩,
  ⟨17474, .support (SupportBatch39.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok24 (by rfl) (by rfl))⟩,
  ⟨17476, .support (SupportBatch39.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok24 (by rfl) (by rfl))⟩,
  ⟨17478, .support (SupportBatch39.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok24 (by rfl) (by rfl))⟩,
  ⟨17479, .support (SupportBatch39.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok24 (by rfl) (by rfl))⟩,
  ⟨17480, .support (SupportBatch39.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok25 (by rfl) (by rfl))⟩,
  ⟨17481, .support (SupportBatch39.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok25 (by rfl) (by rfl))⟩,
  ⟨17483, .support (SupportBatch39.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok25 (by rfl) (by rfl))⟩,
  ⟨17484, .positive (stress1Chunk_sound StressBatch2.ok5 17484 (by decide))⟩,
  ⟨17485, .support (SupportBatch39.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok25 (by rfl) (by rfl))⟩,
  ⟨17486, .support (SupportBatch39.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok26 (by rfl) (by rfl))⟩,
  ⟨17487, .support (SupportBatch39.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok26 (by rfl) (by rfl))⟩,
  ⟨17488, .support (SupportBatch39.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok26 (by rfl) (by rfl))⟩,
  ⟨17489, .support (SupportBatch39.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok26 (by rfl) (by rfl))⟩,
  ⟨17490, .support (SupportBatch39.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok27 (by rfl) (by rfl))⟩,
  ⟨17491, .support (SupportBatch39.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok27 (by rfl) (by rfl))⟩,
  ⟨17494, .support (SupportBatch39.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok28 (by rfl) (by rfl))⟩,
  ⟨17498, .support (SupportBatch39.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok29 (by rfl) (by rfl))⟩,
  ⟨17499, .support (SupportBatch39.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok29 (by rfl) (by rfl))⟩,
  ⟨17501, .support (SupportBatch39.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok29 (by rfl) (by rfl))⟩,
  ⟨17502, .support (SupportBatch39.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok30 (by rfl) (by rfl))⟩,
  ⟨17506, .support (SupportBatch39.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok30 (by rfl) (by rfl))⟩,
  ⟨17507, .support (SupportBatch39.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok31 (by rfl) (by rfl))⟩,
  ⟨17508, .support (SupportBatch39.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok31 (by rfl) (by rfl))⟩,
  ⟨17510, .positive (stress1Chunk_sound StressBatch2.ok5 17510 (by decide))⟩,
  ⟨17513, .support (SupportBatch39.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok31 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block127.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block127.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes127
