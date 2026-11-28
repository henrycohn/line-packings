module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block50
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch17

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes50
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨9238, .support (SupportBatch17.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok19 (by rfl) (by rfl))⟩,
  ⟨9243, .support (SupportBatch17.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok19 (by rfl) (by rfl))⟩,
  ⟨9244, .support (SupportBatch17.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok19 (by rfl) (by rfl))⟩,
  ⟨9251, .support (SupportBatch17.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok20 (by rfl) (by rfl))⟩,
  ⟨9252, .support (SupportBatch17.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok20 (by rfl) (by rfl))⟩,
  ⟨9254, .support (SupportBatch17.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok20 (by rfl) (by rfl))⟩,
  ⟨9255, .support (SupportBatch17.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok20 (by rfl) (by rfl))⟩,
  ⟨9256, .support (SupportBatch17.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok21 (by rfl) (by rfl))⟩,
  ⟨9257, .support (SupportBatch17.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok21 (by rfl) (by rfl))⟩,
  ⟨9259, .support (SupportBatch17.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok21 (by rfl) (by rfl))⟩,
  ⟨9273, .support (SupportBatch17.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok21 (by rfl) (by rfl))⟩,
  ⟨9275, .support (SupportBatch17.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok22 (by rfl) (by rfl))⟩,
  ⟨9276, .support (SupportBatch17.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok22 (by rfl) (by rfl))⟩,
  ⟨9280, .support (SupportBatch17.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok22 (by rfl) (by rfl))⟩,
  ⟨9281, .support (SupportBatch17.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok22 (by rfl) (by rfl))⟩,
  ⟨9283, .support (SupportBatch17.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok23 (by rfl) (by rfl))⟩,
  ⟨9284, .support (SupportBatch17.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok23 (by rfl) (by rfl))⟩,
  ⟨9285, .support (SupportBatch17.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok23 (by rfl) (by rfl))⟩,
  ⟨9286, .support (SupportBatch17.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok23 (by rfl) (by rfl))⟩,
  ⟨9288, .support (SupportBatch17.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok24 (by rfl) (by rfl))⟩,
  ⟨9322, .support (SupportBatch17.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok24 (by rfl) (by rfl))⟩,
  ⟨9323, .support (SupportBatch17.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok24 (by rfl) (by rfl))⟩,
  ⟨9324, .support (SupportBatch17.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok24 (by rfl) (by rfl))⟩,
  ⟨9325, .support (SupportBatch17.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok25 (by rfl) (by rfl))⟩,
  ⟨9326, .support (SupportBatch17.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok25 (by rfl) (by rfl))⟩,
  ⟨9327, .support (SupportBatch17.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok25 (by rfl) (by rfl))⟩,
  ⟨9330, .support (SupportBatch17.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok25 (by rfl) (by rfl))⟩,
  ⟨9331, .support (SupportBatch17.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok26 (by rfl) (by rfl))⟩,
  ⟨9332, .support (SupportBatch17.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok26 (by rfl) (by rfl))⟩,
  ⟨9336, .support (SupportBatch17.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok26 (by rfl) (by rfl))⟩,
  ⟨9337, .support (SupportBatch17.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok26 (by rfl) (by rfl))⟩,
  ⟨9338, .support (SupportBatch17.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok27 (by rfl) (by rfl))⟩,
  ⟨9343, .support (SupportBatch17.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok27 (by rfl) (by rfl))⟩,
  ⟨9348, .support (SupportBatch17.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok27 (by rfl) (by rfl))⟩,
  ⟨9349, .support (SupportBatch17.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok27 (by rfl) (by rfl))⟩,
  ⟨9351, .support (SupportBatch17.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok28 (by rfl) (by rfl))⟩,
  ⟨9355, .support (SupportBatch17.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok28 (by rfl) (by rfl))⟩,
  ⟨9360, .support (SupportBatch17.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok28 (by rfl) (by rfl))⟩,
  ⟨9361, .support (SupportBatch17.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok28 (by rfl) (by rfl))⟩,
  ⟨9363, .support (SupportBatch17.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok29 (by rfl) (by rfl))⟩,
  ⟨9374, .support (SupportBatch17.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok29 (by rfl) (by rfl))⟩,
  ⟨9379, .support (SupportBatch17.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok29 (by rfl) (by rfl))⟩,
  ⟨9380, .support (SupportBatch17.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok29 (by rfl) (by rfl))⟩,
  ⟨9382, .support (SupportBatch17.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok30 (by rfl) (by rfl))⟩,
  ⟨9435, .support (SupportBatch17.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok30 (by rfl) (by rfl))⟩,
  ⟨9436, .support (SupportBatch17.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok30 (by rfl) (by rfl))⟩,
  ⟨9445, .support (SupportBatch17.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok30 (by rfl) (by rfl))⟩,
  ⟨9447, .support (SupportBatch17.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok31 (by rfl) (by rfl))⟩,
  ⟨9455, .support (SupportBatch17.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok31 (by rfl) (by rfl))⟩,
  ⟨9461, .support (SupportBatch17.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok31 (by rfl) (by rfl))⟩,
  ⟨9543, .support (SupportBatch17.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok31 (by rfl) (by rfl))⟩,
  ⟨9544, .positive (stress1Chunk_sound StressBatch1.ok8 9544 (by decide))⟩,
  ⟨9545, .support (SupportBatch17.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok32 (by rfl) (by rfl))⟩,
  ⟨9549, .support (SupportBatch17.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok32 (by rfl) (by rfl))⟩,
  ⟨9550, .support (SupportBatch17.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok32 (by rfl) (by rfl))⟩,
  ⟨9551, .support (SupportBatch17.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok32 (by rfl) (by rfl))⟩,
  ⟨9552, .support (SupportBatch17.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok33 (by rfl) (by rfl))⟩,
  ⟨9553, .support (SupportBatch17.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok33 (by rfl) (by rfl))⟩,
  ⟨9554, .support (SupportBatch17.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok33 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block50.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block50.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes50
