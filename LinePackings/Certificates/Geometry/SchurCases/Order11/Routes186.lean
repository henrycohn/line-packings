module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block186
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch52
public import LinePackings.Certificates.Cases.Order11.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes186
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨29332, .support (SupportBatch52.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok43 (by rfl) (by rfl))⟩,
  ⟨29336, .support (SupportBatch52.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok43 (by rfl) (by rfl))⟩,
  ⟨29337, .support (SupportBatch52.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok44 (by rfl) (by rfl))⟩,
  ⟨29339, .support (SupportBatch52.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok44 (by rfl) (by rfl))⟩,
  ⟨29347, .support (SupportBatch52.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok44 (by rfl) (by rfl))⟩,
  ⟨29348, .support (SupportBatch52.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok44 (by rfl) (by rfl))⟩,
  ⟨29351, .support (SupportBatch52.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok45 (by rfl) (by rfl))⟩,
  ⟨29352, .support (SupportBatch52.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok45 (by rfl) (by rfl))⟩,
  ⟨29354, .support (SupportBatch52.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok45 (by rfl) (by rfl))⟩,
  ⟨29357, .support (SupportBatch52.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok45 (by rfl) (by rfl))⟩,
  ⟨29359, .support (SupportBatch52.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok46 (by rfl) (by rfl))⟩,
  ⟨29361, .support (SupportBatch52.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok46 (by rfl) (by rfl))⟩,
  ⟨29372, .support (SupportBatch52.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok46 (by rfl) (by rfl))⟩,
  ⟨29412, .support (SupportBatch52.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok47 (by rfl) (by rfl))⟩,
  ⟨29467, .support (SupportBatch52.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok47 (by rfl) (by rfl))⟩,
  ⟨29510, .support (SupportBatch52.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok47 (by rfl) (by rfl))⟩,
  ⟨29547, .support (SupportBatch52.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok47 (by rfl) (by rfl))⟩,
  ⟨29568, .support (SupportBatch52.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok48 (by rfl) (by rfl))⟩,
  ⟨29595, .support (SupportBatch52.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok48 (by rfl) (by rfl))⟩,
  ⟨29604, .support (SupportBatch52.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok48 (by rfl) (by rfl))⟩,
  ⟨29653, .support (SupportBatch52.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok48 (by rfl) (by rfl))⟩,
  ⟨29665, .support (SupportBatch52.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok49 (by rfl) (by rfl))⟩,
  ⟨29696, .support (SupportBatch53.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok1 (by rfl) (by rfl))⟩,
  ⟨29718, .support (SupportBatch53.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok1 (by rfl) (by rfl))⟩,
  ⟨29751, .support (SupportBatch53.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok2 (by rfl) (by rfl))⟩,
  ⟨29753, .support (SupportBatch53.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok2 (by rfl) (by rfl))⟩,
  ⟨29762, .support (SupportBatch53.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok3 (by rfl) (by rfl))⟩,
  ⟨29767, .support (SupportBatch53.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok3 (by rfl) (by rfl))⟩,
  ⟨29775, .support (SupportBatch53.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok3 (by rfl) (by rfl))⟩,
  ⟨29784, .support (SupportBatch53.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok3 (by rfl) (by rfl))⟩,
  ⟨29787, .support (SupportBatch53.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok4 (by rfl) (by rfl))⟩,
  ⟨29798, .support (SupportBatch53.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok4 (by rfl) (by rfl))⟩,
  ⟨29819, .support (SupportBatch53.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok5 (by rfl) (by rfl))⟩,
  ⟨29822, .support (SupportBatch53.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block186.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block186.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes186
