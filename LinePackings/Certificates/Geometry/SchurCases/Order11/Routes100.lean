module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block100
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes100
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15483, .support (SupportBatch32.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok25 (by rfl) (by rfl))⟩,
  ⟨15484, .support (SupportBatch32.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok25 (by rfl) (by rfl))⟩,
  ⟨15486, .support (SupportBatch32.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok25 (by rfl) (by rfl))⟩,
  ⟨15487, .support (SupportBatch32.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok26 (by rfl) (by rfl))⟩,
  ⟨15488, .support (SupportBatch32.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok26 (by rfl) (by rfl))⟩,
  ⟨15491, .support (SupportBatch32.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok26 (by rfl) (by rfl))⟩,
  ⟨15492, .support (SupportBatch32.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok26 (by rfl) (by rfl))⟩,
  ⟨15493, .support (SupportBatch32.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok27 (by rfl) (by rfl))⟩,
  ⟨15494, .support (SupportBatch32.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok27 (by rfl) (by rfl))⟩,
  ⟨15495, .support (SupportBatch32.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok27 (by rfl) (by rfl))⟩,
  ⟨15497, .support (SupportBatch32.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok27 (by rfl) (by rfl))⟩,
  ⟨15499, .support (SupportBatch32.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok28 (by rfl) (by rfl))⟩,
  ⟨15500, .support (SupportBatch32.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok28 (by rfl) (by rfl))⟩,
  ⟨15502, .support (SupportBatch32.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok28 (by rfl) (by rfl))⟩,
  ⟨15503, .support (SupportBatch32.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok28 (by rfl) (by rfl))⟩,
  ⟨15504, .support (SupportBatch32.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok29 (by rfl) (by rfl))⟩,
  ⟨15507, .support (SupportBatch32.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok29 (by rfl) (by rfl))⟩,
  ⟨15508, .support (SupportBatch32.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok29 (by rfl) (by rfl))⟩,
  ⟨15509, .support (SupportBatch32.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok29 (by rfl) (by rfl))⟩,
  ⟨15511, .support (SupportBatch32.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok30 (by rfl) (by rfl))⟩,
  ⟨15514, .support (SupportBatch32.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok30 (by rfl) (by rfl))⟩,
  ⟨15516, .support (SupportBatch32.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok30 (by rfl) (by rfl))⟩,
  ⟨15517, .support (SupportBatch32.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok30 (by rfl) (by rfl))⟩,
  ⟨15522, .support (SupportBatch32.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok31 (by rfl) (by rfl))⟩,
  ⟨15529, .support (SupportBatch32.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok31 (by rfl) (by rfl))⟩,
  ⟨15535, .support (SupportBatch32.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok31 (by rfl) (by rfl))⟩,
  ⟨15536, .support (SupportBatch32.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok31 (by rfl) (by rfl))⟩,
  ⟨15537, .support (SupportBatch32.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok32 (by rfl) (by rfl))⟩,
  ⟨15538, .support (SupportBatch32.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok32 (by rfl) (by rfl))⟩,
  ⟨15539, .support (SupportBatch32.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok32 (by rfl) (by rfl))⟩,
  ⟨15540, .support (SupportBatch32.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok32 (by rfl) (by rfl))⟩,
  ⟨15541, .support (SupportBatch32.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok33 (by rfl) (by rfl))⟩,
  ⟨15542, .support (SupportBatch32.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok33 (by rfl) (by rfl))⟩,
  ⟨15543, .support (SupportBatch32.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok33 (by rfl) (by rfl))⟩,
  ⟨15544, .support (SupportBatch32.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok33 (by rfl) (by rfl))⟩,
  ⟨15545, .support (SupportBatch32.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok34 (by rfl) (by rfl))⟩,
  ⟨15546, .support (SupportBatch32.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok34 (by rfl) (by rfl))⟩,
  ⟨15547, .support (SupportBatch32.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok34 (by rfl) (by rfl))⟩,
  ⟨15548, .support (SupportBatch32.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok34 (by rfl) (by rfl))⟩,
  ⟨15549, .support (SupportBatch32.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok35 (by rfl) (by rfl))⟩,
  ⟨15550, .support (SupportBatch32.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok35 (by rfl) (by rfl))⟩,
  ⟨15551, .support (SupportBatch32.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok35 (by rfl) (by rfl))⟩,
  ⟨15552, .support (SupportBatch32.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok35 (by rfl) (by rfl))⟩,
  ⟨15554, .support (SupportBatch32.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok36 (by rfl) (by rfl))⟩,
  ⟨15555, .support (SupportBatch32.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok36 (by rfl) (by rfl))⟩,
  ⟨15556, .support (SupportBatch32.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok36 (by rfl) (by rfl))⟩,
  ⟨15557, .support (SupportBatch32.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok36 (by rfl) (by rfl))⟩,
  ⟨15558, .support (SupportBatch32.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok37 (by rfl) (by rfl))⟩,
  ⟨15560, .support (SupportBatch32.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok37 (by rfl) (by rfl))⟩,
  ⟨15561, .support (SupportBatch32.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok37 (by rfl) (by rfl))⟩,
  ⟨15562, .support (SupportBatch32.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok37 (by rfl) (by rfl))⟩,
  ⟨15563, .support (SupportBatch32.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok38 (by rfl) (by rfl))⟩,
  ⟨15564, .support (SupportBatch32.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block100.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block100.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes100
