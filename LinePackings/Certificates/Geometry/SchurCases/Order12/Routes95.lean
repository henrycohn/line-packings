module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block95
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes95
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6225, .support (SupportBatch22.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok25 (by rfl) (by rfl))⟩,
  ⟨6226, .support (SupportBatch22.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok26 (by rfl) (by rfl))⟩,
  ⟨6231, .support (SupportBatch22.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok26 (by rfl) (by rfl))⟩,
  ⟨6232, .support (SupportBatch22.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok26 (by rfl) (by rfl))⟩,
  ⟨6233, .support (SupportBatch22.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok26 (by rfl) (by rfl))⟩,
  ⟨6234, .positive (stress1Chunk_sound StressBatch1.ok10 6234 (by decide))⟩,
  ⟨6235, .support (SupportBatch22.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok27 (by rfl) (by rfl))⟩,
  ⟨6236, .support (SupportBatch22.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok27 (by rfl) (by rfl))⟩,
  ⟨6237, .support (SupportBatch22.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok27 (by rfl) (by rfl))⟩,
  ⟨6238, .support (SupportBatch22.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok27 (by rfl) (by rfl))⟩,
  ⟨6240, .support (SupportBatch22.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok28 (by rfl) (by rfl))⟩,
  ⟨6241, .support (SupportBatch22.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok28 (by rfl) (by rfl))⟩,
  ⟨6242, .support (SupportBatch22.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok28 (by rfl) (by rfl))⟩,
  ⟨6243, .support (SupportBatch22.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok28 (by rfl) (by rfl))⟩,
  ⟨6245, .support (SupportBatch22.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok29 (by rfl) (by rfl))⟩,
  ⟨6246, .support (SupportBatch22.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok29 (by rfl) (by rfl))⟩,
  ⟨6247, .support (SupportBatch22.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok29 (by rfl) (by rfl))⟩,
  ⟨6248, .support (SupportBatch22.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok29 (by rfl) (by rfl))⟩,
  ⟨6249, .support (SupportBatch22.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok30 (by rfl) (by rfl))⟩,
  ⟨6250, .support (SupportBatch22.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok30 (by rfl) (by rfl))⟩,
  ⟨6251, .support (SupportBatch22.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok30 (by rfl) (by rfl))⟩,
  ⟨6253, .support (SupportBatch22.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok30 (by rfl) (by rfl))⟩,
  ⟨6254, .support (SupportBatch22.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok31 (by rfl) (by rfl))⟩,
  ⟨6255, .support (SupportBatch22.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok31 (by rfl) (by rfl))⟩,
  ⟨6257, .support (SupportBatch22.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok31 (by rfl) (by rfl))⟩,
  ⟨6258, .support (SupportBatch22.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok31 (by rfl) (by rfl))⟩,
  ⟨6260, .support (SupportBatch22.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok32 (by rfl) (by rfl))⟩,
  ⟨6261, .support (SupportBatch22.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok32 (by rfl) (by rfl))⟩,
  ⟨6262, .support (SupportBatch22.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok32 (by rfl) (by rfl))⟩,
  ⟨6263, .support (SupportBatch22.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok32 (by rfl) (by rfl))⟩,
  ⟨6264, .support (SupportBatch22.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok33 (by rfl) (by rfl))⟩,
  ⟨6266, .support (SupportBatch22.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok33 (by rfl) (by rfl))⟩,
  ⟨6268, .support (SupportBatch22.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok33 (by rfl) (by rfl))⟩,
  ⟨6269, .support (SupportBatch22.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok33 (by rfl) (by rfl))⟩,
  ⟨6270, .support (SupportBatch22.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok34 (by rfl) (by rfl))⟩,
  ⟨6271, .support (SupportBatch22.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok34 (by rfl) (by rfl))⟩,
  ⟨6273, .support (SupportBatch22.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok34 (by rfl) (by rfl))⟩,
  ⟨6278, .support (SupportBatch22.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok34 (by rfl) (by rfl))⟩,
  ⟨6280, .support (SupportBatch22.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok35 (by rfl) (by rfl))⟩,
  ⟨6281, .support (SupportBatch22.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok35 (by rfl) (by rfl))⟩,
  ⟨6283, .support (SupportBatch22.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok35 (by rfl) (by rfl))⟩,
  ⟨6285, .support (SupportBatch22.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok35 (by rfl) (by rfl))⟩,
  ⟨6286, .support (SupportBatch22.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok36 (by rfl) (by rfl))⟩,
  ⟨6288, .support (SupportBatch22.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok36 (by rfl) (by rfl))⟩,
  ⟨6289, .support (SupportBatch22.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block95.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block95.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes95
