module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block109
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes109
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16112, .support (SupportBatch34.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok35 (by rfl) (by rfl))⟩,
  ⟨16113, .support (SupportBatch34.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok35 (by rfl) (by rfl))⟩,
  ⟨16114, .support (SupportBatch34.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok36 (by rfl) (by rfl))⟩,
  ⟨16115, .support (SupportBatch34.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok36 (by rfl) (by rfl))⟩,
  ⟨16117, .support (SupportBatch34.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok36 (by rfl) (by rfl))⟩,
  ⟨16118, .support (SupportBatch34.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok36 (by rfl) (by rfl))⟩,
  ⟨16119, .support (SupportBatch34.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok37 (by rfl) (by rfl))⟩,
  ⟨16120, .support (SupportBatch34.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok37 (by rfl) (by rfl))⟩,
  ⟨16121, .support (SupportBatch34.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok37 (by rfl) (by rfl))⟩,
  ⟨16123, .support (SupportBatch34.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok37 (by rfl) (by rfl))⟩,
  ⟨16124, .support (SupportBatch34.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok38 (by rfl) (by rfl))⟩,
  ⟨16125, .support (SupportBatch34.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok38 (by rfl) (by rfl))⟩,
  ⟨16126, .support (SupportBatch34.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok38 (by rfl) (by rfl))⟩,
  ⟨16128, .support (SupportBatch34.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok38 (by rfl) (by rfl))⟩,
  ⟨16130, .support (SupportBatch34.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok39 (by rfl) (by rfl))⟩,
  ⟨16131, .support (SupportBatch34.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok39 (by rfl) (by rfl))⟩,
  ⟨16139, .support (SupportBatch34.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok39 (by rfl) (by rfl))⟩,
  ⟨16140, .support (SupportBatch34.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok39 (by rfl) (by rfl))⟩,
  ⟨16141, .positive (stress1Chunk_sound StressBatch2.ok4 16141 (by decide))⟩,
  ⟨16142, .support (SupportBatch34.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok40 (by rfl) (by rfl))⟩,
  ⟨16143, .support (SupportBatch34.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok40 (by rfl) (by rfl))⟩,
  ⟨16144, .support (SupportBatch34.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok40 (by rfl) (by rfl))⟩,
  ⟨16146, .support (SupportBatch34.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok40 (by rfl) (by rfl))⟩,
  ⟨16148, .support (SupportBatch34.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok41 (by rfl) (by rfl))⟩,
  ⟨16150, .support (SupportBatch34.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok41 (by rfl) (by rfl))⟩,
  ⟨16153, .support (SupportBatch34.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok41 (by rfl) (by rfl))⟩,
  ⟨16154, .support (SupportBatch34.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok41 (by rfl) (by rfl))⟩,
  ⟨16157, .support (SupportBatch34.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok42 (by rfl) (by rfl))⟩,
  ⟨16158, .support (SupportBatch34.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok42 (by rfl) (by rfl))⟩,
  ⟨16159, .support (SupportBatch34.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok42 (by rfl) (by rfl))⟩,
  ⟨16161, .support (SupportBatch34.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok43 (by rfl) (by rfl))⟩,
  ⟨16162, .support (SupportBatch34.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok43 (by rfl) (by rfl))⟩,
  ⟨16163, .support (SupportBatch34.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok43 (by rfl) (by rfl))⟩,
  ⟨16164, .support (SupportBatch34.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok44 (by rfl) (by rfl))⟩,
  ⟨16165, .support (SupportBatch34.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok44 (by rfl) (by rfl))⟩,
  ⟨16166, .support (SupportBatch34.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok44 (by rfl) (by rfl))⟩,
  ⟨16167, .support (SupportBatch34.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok44 (by rfl) (by rfl))⟩,
  ⟨16168, .support (SupportBatch34.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok45 (by rfl) (by rfl))⟩,
  ⟨16169, .support (SupportBatch34.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok45 (by rfl) (by rfl))⟩,
  ⟨16170, .support (SupportBatch34.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok45 (by rfl) (by rfl))⟩,
  ⟨16172, .support (SupportBatch34.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok45 (by rfl) (by rfl))⟩,
  ⟨16173, .support (SupportBatch34.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok46 (by rfl) (by rfl))⟩,
  ⟨16174, .support (SupportBatch34.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok46 (by rfl) (by rfl))⟩,
  ⟨16175, .support (SupportBatch34.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok46 (by rfl) (by rfl))⟩,
  ⟨16176, .support (SupportBatch34.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok46 (by rfl) (by rfl))⟩,
  ⟨16178, .support (SupportBatch34.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok47 (by rfl) (by rfl))⟩,
  ⟨16179, .support (SupportBatch34.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok47 (by rfl) (by rfl))⟩,
  ⟨16180, .support (SupportBatch34.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok47 (by rfl) (by rfl))⟩,
  ⟨16181, .support (SupportBatch34.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok47 (by rfl) (by rfl))⟩,
  ⟨16182, .support (SupportBatch34.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok48 (by rfl) (by rfl))⟩,
  ⟨16184, .support (SupportBatch34.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block109.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block109.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes109
