module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block44
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch15

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes44
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨8127, .support (SupportBatch15.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok22 (by rfl) (by rfl))⟩,
  ⟨8128, .support (SupportBatch15.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok22 (by rfl) (by rfl))⟩,
  ⟨8129, .support (SupportBatch15.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok22 (by rfl) (by rfl))⟩,
  ⟨8131, .support (SupportBatch15.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok23 (by rfl) (by rfl))⟩,
  ⟨8132, .support (SupportBatch15.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok23 (by rfl) (by rfl))⟩,
  ⟨8133, .support (SupportBatch15.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok23 (by rfl) (by rfl))⟩,
  ⟨8134, .support (SupportBatch15.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok24 (by rfl) (by rfl))⟩,
  ⟨8135, .support (SupportBatch15.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok24 (by rfl) (by rfl))⟩,
  ⟨8136, .support (SupportBatch15.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok24 (by rfl) (by rfl))⟩,
  ⟨8137, .support (SupportBatch15.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok24 (by rfl) (by rfl))⟩,
  ⟨8138, .support (SupportBatch15.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok25 (by rfl) (by rfl))⟩,
  ⟨8139, .support (SupportBatch15.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok25 (by rfl) (by rfl))⟩,
  ⟨8140, .support (SupportBatch15.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok25 (by rfl) (by rfl))⟩,
  ⟨8141, .support (SupportBatch15.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok25 (by rfl) (by rfl))⟩,
  ⟨8142, .support (SupportBatch15.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok26 (by rfl) (by rfl))⟩,
  ⟨8160, .support (SupportBatch15.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok26 (by rfl) (by rfl))⟩,
  ⟨8161, .support (SupportBatch15.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok26 (by rfl) (by rfl))⟩,
  ⟨8162, .positive (stress1Chunk_sound StressBatch1.ok7 8162 (by decide))⟩,
  ⟨8163, .support (SupportBatch15.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok26 (by rfl) (by rfl))⟩,
  ⟨8164, .positive (stress1Chunk_sound StressBatch1.ok7 8164 (by decide))⟩,
  ⟨8165, .support (SupportBatch15.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok27 (by rfl) (by rfl))⟩,
  ⟨8166, .positive (stress1Chunk_sound StressBatch1.ok7 8166 (by decide))⟩,
  ⟨8167, .support (SupportBatch15.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok27 (by rfl) (by rfl))⟩,
  ⟨8168, .support (SupportBatch15.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok27 (by rfl) (by rfl))⟩,
  ⟨8169, .support (SupportBatch15.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok27 (by rfl) (by rfl))⟩,
  ⟨8170, .support (SupportBatch15.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok28 (by rfl) (by rfl))⟩,
  ⟨8171, .support (SupportBatch15.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok28 (by rfl) (by rfl))⟩,
  ⟨8172, .support (SupportBatch15.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok28 (by rfl) (by rfl))⟩,
  ⟨8173, .support (SupportBatch15.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok28 (by rfl) (by rfl))⟩,
  ⟨8174, .support (SupportBatch15.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok29 (by rfl) (by rfl))⟩,
  ⟨8175, .support (SupportBatch15.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok29 (by rfl) (by rfl))⟩,
  ⟨8176, .support (SupportBatch15.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok29 (by rfl) (by rfl))⟩,
  ⟨8177, .support (SupportBatch15.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok29 (by rfl) (by rfl))⟩,
  ⟨8179, .support (SupportBatch15.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok30 (by rfl) (by rfl))⟩,
  ⟨8181, .support (SupportBatch15.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok30 (by rfl) (by rfl))⟩,
  ⟨8182, .support (SupportBatch15.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok30 (by rfl) (by rfl))⟩,
  ⟨8184, .support (SupportBatch15.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok30 (by rfl) (by rfl))⟩,
  ⟨8198, .support (SupportBatch15.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok31 (by rfl) (by rfl))⟩,
  ⟨8199, .support (SupportBatch15.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok31 (by rfl) (by rfl))⟩,
  ⟨8200, .support (SupportBatch15.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok31 (by rfl) (by rfl))⟩,
  ⟨8201, .support (SupportBatch15.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok31 (by rfl) (by rfl))⟩,
  ⟨8202, .support (SupportBatch15.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok32 (by rfl) (by rfl))⟩,
  ⟨8203, .support (SupportBatch15.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok32 (by rfl) (by rfl))⟩,
  ⟨8204, .support (SupportBatch15.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok32 (by rfl) (by rfl))⟩,
  ⟨8205, .support (SupportBatch15.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok32 (by rfl) (by rfl))⟩,
  ⟨8206, .support (SupportBatch15.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok33 (by rfl) (by rfl))⟩,
  ⟨8207, .support (SupportBatch15.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok33 (by rfl) (by rfl))⟩,
  ⟨8208, .support (SupportBatch15.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok33 (by rfl) (by rfl))⟩,
  ⟨8209, .support (SupportBatch15.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok33 (by rfl) (by rfl))⟩,
  ⟨8215, .support (SupportBatch15.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok34 (by rfl) (by rfl))⟩,
  ⟨8216, .support (SupportBatch15.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok34 (by rfl) (by rfl))⟩,
  ⟨8217, .support (SupportBatch15.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok34 (by rfl) (by rfl))⟩,
  ⟨8218, .support (SupportBatch15.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok34 (by rfl) (by rfl))⟩,
  ⟨8219, .support (SupportBatch15.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok35 (by rfl) (by rfl))⟩,
  ⟨8220, .support (SupportBatch15.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok35 (by rfl) (by rfl))⟩,
  ⟨8221, .support (SupportBatch15.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok35 (by rfl) (by rfl))⟩,
  ⟨8222, .support (SupportBatch15.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok35 (by rfl) (by rfl))⟩,
  ⟨8223, .support (SupportBatch15.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok36 (by rfl) (by rfl))⟩,
  ⟨8224, .support (SupportBatch15.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok36 (by rfl) (by rfl))⟩,
  ⟨8225, .support (SupportBatch15.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok36 (by rfl) (by rfl))⟩,
  ⟨8226, .support (SupportBatch15.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok36 (by rfl) (by rfl))⟩,
  ⟨8227, .support (SupportBatch15.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok37 (by rfl) (by rfl))⟩,
  ⟨8228, .support (SupportBatch15.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok37 (by rfl) (by rfl))⟩,
  ⟨8229, .support (SupportBatch15.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok37 (by rfl) (by rfl))⟩,
  ⟨8230, .support (SupportBatch15.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block44.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block44.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes44
