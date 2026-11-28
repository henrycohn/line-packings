module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block250
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes250
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14443, .support (SupportBatch52.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok35 (by rfl) (by rfl))⟩,
  ⟨14446, .support (SupportBatch52.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok35 (by rfl) (by rfl))⟩,
  ⟨14447, .support (SupportBatch52.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok35 (by rfl) (by rfl))⟩,
  ⟨14453, .support (SupportBatch52.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok36 (by rfl) (by rfl))⟩,
  ⟨14454, .support (SupportBatch52.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok36 (by rfl) (by rfl))⟩,
  ⟨14455, .support (SupportBatch52.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok37 (by rfl) (by rfl))⟩,
  ⟨14459, .support (SupportBatch52.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok37 (by rfl) (by rfl))⟩,
  ⟨14460, .support (SupportBatch52.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok38 (by rfl) (by rfl))⟩,
  ⟨14463, .support (SupportBatch52.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok38 (by rfl) (by rfl))⟩,
  ⟨14465, .support (SupportBatch52.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok38 (by rfl) (by rfl))⟩,
  ⟨14467, .support (SupportBatch52.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok39 (by rfl) (by rfl))⟩,
  ⟨14468, .support (SupportBatch52.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok39 (by rfl) (by rfl))⟩,
  ⟨14471, .support (SupportBatch52.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok39 (by rfl) (by rfl))⟩,
  ⟨14474, .support (SupportBatch52.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok40 (by rfl) (by rfl))⟩,
  ⟨14475, .support (SupportBatch52.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok40 (by rfl) (by rfl))⟩,
  ⟨14479, .support (SupportBatch52.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok41 (by rfl) (by rfl))⟩,
  ⟨14480, .support (SupportBatch52.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok41 (by rfl) (by rfl))⟩,
  ⟨14482, .support (SupportBatch52.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok41 (by rfl) (by rfl))⟩,
  ⟨14486, .support (SupportBatch52.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok42 (by rfl) (by rfl))⟩,
  ⟨14489, .support (SupportBatch52.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok42 (by rfl) (by rfl))⟩,
  ⟨14490, .support (SupportBatch52.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok43 (by rfl) (by rfl))⟩,
  ⟨14493, .support (SupportBatch52.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok43 (by rfl) (by rfl))⟩,
  ⟨14494, .support (SupportBatch52.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok43 (by rfl) (by rfl))⟩,
  ⟨14495, .support (SupportBatch52.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok43 (by rfl) (by rfl))⟩,
  ⟨14500, .support (SupportBatch52.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok44 (by rfl) (by rfl))⟩,
  ⟨14505, .support (SupportBatch52.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok44 (by rfl) (by rfl))⟩,
  ⟨14507, .support (SupportBatch52.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok44 (by rfl) (by rfl))⟩,
  ⟨14509, .support (SupportBatch52.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok44 (by rfl) (by rfl))⟩,
  ⟨14511, .support (SupportBatch52.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok45 (by rfl) (by rfl))⟩,
  ⟨14512, .positive (stress1Chunk_sound StressBatch2.ok12 14512 (by decide))⟩,
  ⟨14513, .support (SupportBatch52.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok45 (by rfl) (by rfl))⟩,
  ⟨14514, .support (SupportBatch52.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok45 (by rfl) (by rfl))⟩,
  ⟨14515, .support (SupportBatch52.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok45 (by rfl) (by rfl))⟩,
  ⟨14516, .support (SupportBatch52.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok46 (by rfl) (by rfl))⟩,
  ⟨14518, .support (SupportBatch52.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok46 (by rfl) (by rfl))⟩,
  ⟨14522, .support (SupportBatch52.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block250.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block250.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes250
