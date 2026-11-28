module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block180
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch51

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes180
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨26177, .support (SupportBatch51.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok23 (by rfl) (by rfl))⟩,
  ⟨26178, .support (SupportBatch51.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok23 (by rfl) (by rfl))⟩,
  ⟨26179, .support (SupportBatch51.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok24 (by rfl) (by rfl))⟩,
  ⟨26180, .support (SupportBatch51.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok24 (by rfl) (by rfl))⟩,
  ⟨26181, .support (SupportBatch51.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok24 (by rfl) (by rfl))⟩,
  ⟨26184, .support (SupportBatch51.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok24 (by rfl) (by rfl))⟩,
  ⟨26186, .support (SupportBatch51.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok25 (by rfl) (by rfl))⟩,
  ⟨26207, .support (SupportBatch51.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok25 (by rfl) (by rfl))⟩,
  ⟨26225, .support (SupportBatch51.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok25 (by rfl) (by rfl))⟩,
  ⟨26257, .support (SupportBatch51.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok25 (by rfl) (by rfl))⟩,
  ⟨26317, .support (SupportBatch51.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok26 (by rfl) (by rfl))⟩,
  ⟨26332, .support (SupportBatch51.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok26 (by rfl) (by rfl))⟩,
  ⟨26333, .support (SupportBatch51.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok26 (by rfl) (by rfl))⟩,
  ⟨26334, .support (SupportBatch51.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok27 (by rfl) (by rfl))⟩,
  ⟨26335, .support (SupportBatch51.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok27 (by rfl) (by rfl))⟩,
  ⟨26354, .support (SupportBatch51.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok27 (by rfl) (by rfl))⟩,
  ⟨26360, .support (SupportBatch51.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok27 (by rfl) (by rfl))⟩,
  ⟨26361, .support (SupportBatch51.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok28 (by rfl) (by rfl))⟩,
  ⟨26371, .support (SupportBatch51.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok28 (by rfl) (by rfl))⟩,
  ⟨26401, .support (SupportBatch51.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok28 (by rfl) (by rfl))⟩,
  ⟨26437, .support (SupportBatch51.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok29 (by rfl) (by rfl))⟩,
  ⟨26452, .support (SupportBatch51.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok29 (by rfl) (by rfl))⟩,
  ⟨26453, .support (SupportBatch51.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok30 (by rfl) (by rfl))⟩,
  ⟨26454, .support (SupportBatch51.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok30 (by rfl) (by rfl))⟩,
  ⟨26456, .support (SupportBatch51.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok30 (by rfl) (by rfl))⟩,
  ⟨26458, .support (SupportBatch51.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok30 (by rfl) (by rfl))⟩,
  ⟨26471, .support (SupportBatch51.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok31 (by rfl) (by rfl))⟩,
  ⟨26477, .support (SupportBatch51.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok31 (by rfl) (by rfl))⟩,
  ⟨26508, .support (SupportBatch51.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok31 (by rfl) (by rfl))⟩,
  ⟨26542, .support (SupportBatch51.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok31 (by rfl) (by rfl))⟩,
  ⟨26544, .support (SupportBatch51.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok32 (by rfl) (by rfl))⟩,
  ⟨26547, .support (SupportBatch51.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok32 (by rfl) (by rfl))⟩,
  ⟨26549, .support (SupportBatch51.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok32 (by rfl) (by rfl))⟩,
  ⟨26552, .support (SupportBatch51.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok32 (by rfl) (by rfl))⟩,
  ⟨26555, .support (SupportBatch51.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok33 (by rfl) (by rfl))⟩,
  ⟨26558, .support (SupportBatch51.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok33 (by rfl) (by rfl))⟩,
  ⟨26560, .support (SupportBatch51.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok33 (by rfl) (by rfl))⟩,
  ⟨26562, .support (SupportBatch51.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok34 (by rfl) (by rfl))⟩,
  ⟨26564, .support (SupportBatch51.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok34 (by rfl) (by rfl))⟩,
  ⟨26572, .support (SupportBatch51.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok35 (by rfl) (by rfl))⟩,
  ⟨26582, .support (SupportBatch51.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok35 (by rfl) (by rfl))⟩,
  ⟨26584, .support (SupportBatch51.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok36 (by rfl) (by rfl))⟩,
  ⟨26587, .support (SupportBatch51.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok36 (by rfl) (by rfl))⟩,
  ⟨26596, .support (SupportBatch51.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok36 (by rfl) (by rfl))⟩,
  ⟨26598, .support (SupportBatch51.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok36 (by rfl) (by rfl))⟩,
  ⟨26599, .support (SupportBatch51.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok37 (by rfl) (by rfl))⟩,
  ⟨26627, .support (SupportBatch51.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok37 (by rfl) (by rfl))⟩,
  ⟨26683, .support (SupportBatch51.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok37 (by rfl) (by rfl))⟩,
  ⟨26729, .support (SupportBatch51.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok38 (by rfl) (by rfl))⟩,
  ⟨26730, .support (SupportBatch51.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok38 (by rfl) (by rfl))⟩,
  ⟨26754, .support (SupportBatch51.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok38 (by rfl) (by rfl))⟩,
  ⟨26758, .support (SupportBatch51.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok39 (by rfl) (by rfl))⟩,
  ⟨26761, .support (SupportBatch51.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok39 (by rfl) (by rfl))⟩,
  ⟨26784, .support (SupportBatch51.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block180.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block180.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes180
