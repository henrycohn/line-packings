module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block176
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes176
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨25297, .support (SupportBatch50.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok25 (by rfl) (by rfl))⟩,
  ⟨25298, .support (SupportBatch50.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok25 (by rfl) (by rfl))⟩,
  ⟨25299, .support (SupportBatch50.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok26 (by rfl) (by rfl))⟩,
  ⟨25300, .support (SupportBatch50.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok26 (by rfl) (by rfl))⟩,
  ⟨25301, .support (SupportBatch50.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok26 (by rfl) (by rfl))⟩,
  ⟨25302, .support (SupportBatch50.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok26 (by rfl) (by rfl))⟩,
  ⟨25303, .support (SupportBatch50.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok27 (by rfl) (by rfl))⟩,
  ⟨25304, .support (SupportBatch50.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok27 (by rfl) (by rfl))⟩,
  ⟨25305, .support (SupportBatch50.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok27 (by rfl) (by rfl))⟩,
  ⟨25306, .support (SupportBatch50.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok27 (by rfl) (by rfl))⟩,
  ⟨25308, .support (SupportBatch50.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok28 (by rfl) (by rfl))⟩,
  ⟨25309, .support (SupportBatch50.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok28 (by rfl) (by rfl))⟩,
  ⟨25310, .support (SupportBatch50.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok28 (by rfl) (by rfl))⟩,
  ⟨25311, .support (SupportBatch50.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok28 (by rfl) (by rfl))⟩,
  ⟨25312, .support (SupportBatch50.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok29 (by rfl) (by rfl))⟩,
  ⟨25313, .support (SupportBatch50.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok29 (by rfl) (by rfl))⟩,
  ⟨25314, .support (SupportBatch50.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok29 (by rfl) (by rfl))⟩,
  ⟨25316, .support (SupportBatch50.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok29 (by rfl) (by rfl))⟩,
  ⟨25318, .support (SupportBatch50.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok30 (by rfl) (by rfl))⟩,
  ⟨25323, .support (SupportBatch50.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok30 (by rfl) (by rfl))⟩,
  ⟨25330, .support (SupportBatch50.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok30 (by rfl) (by rfl))⟩,
  ⟨25332, .support (SupportBatch50.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok30 (by rfl) (by rfl))⟩,
  ⟨25337, .support (SupportBatch50.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok31 (by rfl) (by rfl))⟩,
  ⟨25338, .support (SupportBatch50.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok31 (by rfl) (by rfl))⟩,
  ⟨25340, .support (SupportBatch50.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok31 (by rfl) (by rfl))⟩,
  ⟨25341, .support (SupportBatch50.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok32 (by rfl) (by rfl))⟩,
  ⟨25342, .support (SupportBatch50.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok32 (by rfl) (by rfl))⟩,
  ⟨25344, .support (SupportBatch50.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok32 (by rfl) (by rfl))⟩,
  ⟨25347, .support (SupportBatch50.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok32 (by rfl) (by rfl))⟩,
  ⟨25349, .support (SupportBatch50.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok33 (by rfl) (by rfl))⟩,
  ⟨25354, .support (SupportBatch50.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok33 (by rfl) (by rfl))⟩,
  ⟨25358, .support (SupportBatch50.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok33 (by rfl) (by rfl))⟩,
  ⟨25360, .support (SupportBatch50.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok34 (by rfl) (by rfl))⟩,
  ⟨25361, .support (SupportBatch50.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok34 (by rfl) (by rfl))⟩,
  ⟨25366, .support (SupportBatch50.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok34 (by rfl) (by rfl))⟩,
  ⟨25384, .support (SupportBatch50.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok34 (by rfl) (by rfl))⟩,
  ⟨25385, .support (SupportBatch50.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok35 (by rfl) (by rfl))⟩,
  ⟨25386, .support (SupportBatch50.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok35 (by rfl) (by rfl))⟩,
  ⟨25387, .support (SupportBatch50.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok35 (by rfl) (by rfl))⟩,
  ⟨25389, .support (SupportBatch50.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok35 (by rfl) (by rfl))⟩,
  ⟨25390, .support (SupportBatch50.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block176.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block176.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes176
