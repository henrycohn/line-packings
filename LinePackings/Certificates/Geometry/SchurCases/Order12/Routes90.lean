module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block90
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes90
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5986, .support (SupportBatch21.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok29 (by rfl) (by rfl))⟩,
  ⟨5988, .support (SupportBatch21.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok30 (by rfl) (by rfl))⟩,
  ⟨5989, .support (SupportBatch21.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok30 (by rfl) (by rfl))⟩,
  ⟨5991, .support (SupportBatch21.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok30 (by rfl) (by rfl))⟩,
  ⟨5992, .support (SupportBatch21.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok30 (by rfl) (by rfl))⟩,
  ⟨5993, .support (SupportBatch21.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok31 (by rfl) (by rfl))⟩,
  ⟨5994, .support (SupportBatch21.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok31 (by rfl) (by rfl))⟩,
  ⟨5996, .support (SupportBatch21.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok31 (by rfl) (by rfl))⟩,
  ⟨5997, .support (SupportBatch21.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok31 (by rfl) (by rfl))⟩,
  ⟨5998, .support (SupportBatch21.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok32 (by rfl) (by rfl))⟩,
  ⟨5999, .support (SupportBatch21.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok32 (by rfl) (by rfl))⟩,
  ⟨6000, .support (SupportBatch21.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok32 (by rfl) (by rfl))⟩,
  ⟨6001, .support (SupportBatch21.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok32 (by rfl) (by rfl))⟩,
  ⟨6004, .support (SupportBatch21.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok33 (by rfl) (by rfl))⟩,
  ⟨6009, .positive (stress1Chunk_sound StressBatch1.ok9 6009 (by decide))⟩,
  ⟨6010, .positive (stress1Chunk_sound StressBatch1.ok9 6010 (by decide))⟩,
  ⟨6012, .positive (stress1Chunk_sound StressBatch1.ok9 6012 (by decide))⟩,
  ⟨6013, .support (SupportBatch21.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok34 (by rfl) (by rfl))⟩,
  ⟨6014, .positive (stress1Chunk_sound StressBatch1.ok9 6014 (by decide))⟩,
  ⟨6015, .support (SupportBatch21.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok34 (by rfl) (by rfl))⟩,
  ⟨6016, .support (SupportBatch21.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok35 (by rfl) (by rfl))⟩,
  ⟨6018, .support (SupportBatch21.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok35 (by rfl) (by rfl))⟩,
  ⟨6019, .support (SupportBatch21.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok35 (by rfl) (by rfl))⟩,
  ⟨6020, .support (SupportBatch21.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok36 (by rfl) (by rfl))⟩,
  ⟨6021, .support (SupportBatch21.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok36 (by rfl) (by rfl))⟩,
  ⟨6022, .support (SupportBatch21.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok36 (by rfl) (by rfl))⟩,
  ⟨6024, .support (SupportBatch21.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok36 (by rfl) (by rfl))⟩,
  ⟨6025, .support (SupportBatch21.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok37 (by rfl) (by rfl))⟩,
  ⟨6026, .support (SupportBatch21.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok37 (by rfl) (by rfl))⟩,
  ⟨6027, .support (SupportBatch21.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok37 (by rfl) (by rfl))⟩,
  ⟨6028, .support (SupportBatch21.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok37 (by rfl) (by rfl))⟩,
  ⟨6029, .support (SupportBatch21.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok38 (by rfl) (by rfl))⟩,
  ⟨6030, .support (SupportBatch21.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok38 (by rfl) (by rfl))⟩,
  ⟨6032, .support (SupportBatch21.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok38 (by rfl) (by rfl))⟩,
  ⟨6033, .support (SupportBatch21.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok38 (by rfl) (by rfl))⟩,
  ⟨6034, .support (SupportBatch21.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block90.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block90.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes90
