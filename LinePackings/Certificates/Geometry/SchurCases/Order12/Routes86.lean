module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block86
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch20
public import LinePackings.Certificates.Cases.Order12.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes86
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5804, .support (SupportBatch20.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok43 (by rfl) (by rfl))⟩,
  ⟨5805, .support (SupportBatch20.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok43 (by rfl) (by rfl))⟩,
  ⟨5806, .support (SupportBatch20.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok43 (by rfl) (by rfl))⟩,
  ⟨5808, .support (SupportBatch20.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok43 (by rfl) (by rfl))⟩,
  ⟨5809, .support (SupportBatch20.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok44 (by rfl) (by rfl))⟩,
  ⟨5810, .support (SupportBatch20.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok44 (by rfl) (by rfl))⟩,
  ⟨5811, .support (SupportBatch20.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok44 (by rfl) (by rfl))⟩,
  ⟨5812, .support (SupportBatch20.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok44 (by rfl) (by rfl))⟩,
  ⟨5813, .support (SupportBatch20.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok45 (by rfl) (by rfl))⟩,
  ⟨5814, .support (SupportBatch20.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok45 (by rfl) (by rfl))⟩,
  ⟨5815, .support (SupportBatch20.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok45 (by rfl) (by rfl))⟩,
  ⟨5816, .support (SupportBatch20.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok45 (by rfl) (by rfl))⟩,
  ⟨5817, .support (SupportBatch20.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok46 (by rfl) (by rfl))⟩,
  ⟨5818, .support (SupportBatch20.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok46 (by rfl) (by rfl))⟩,
  ⟨5819, .support (SupportBatch20.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok46 (by rfl) (by rfl))⟩,
  ⟨5820, .support (SupportBatch20.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok46 (by rfl) (by rfl))⟩,
  ⟨5822, .support (SupportBatch20.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok47 (by rfl) (by rfl))⟩,
  ⟨5823, .support (SupportBatch20.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok47 (by rfl) (by rfl))⟩,
  ⟨5824, .support (SupportBatch20.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok47 (by rfl) (by rfl))⟩,
  ⟨5825, .support (SupportBatch20.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok47 (by rfl) (by rfl))⟩,
  ⟨5826, .support (SupportBatch20.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok48 (by rfl) (by rfl))⟩,
  ⟨5827, .support (SupportBatch20.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok48 (by rfl) (by rfl))⟩,
  ⟨5828, .support (SupportBatch20.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok48 (by rfl) (by rfl))⟩,
  ⟨5834, .support (SupportBatch20.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok48 (by rfl) (by rfl))⟩,
  ⟨5835, .support (SupportBatch20.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok49 (by rfl) (by rfl))⟩,
  ⟨5836, .support (SupportBatch20.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok49 (by rfl) (by rfl))⟩,
  ⟨5838, .support (SupportBatch20.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok49 (by rfl) (by rfl))⟩,
  ⟨5841, .support (SupportBatch21.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok0 (by rfl) (by rfl))⟩,
  ⟨5842, .support (SupportBatch21.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok0 (by rfl) (by rfl))⟩,
  ⟨5843, .positive (stress1Chunk_sound StressBatch1.ok9 5843 (by decide))⟩,
  ⟨5844, .positive (stress1Chunk_sound StressBatch1.ok9 5844 (by decide))⟩,
  ⟨5845, .support (SupportBatch21.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok0 (by rfl) (by rfl))⟩,
  ⟨5846, .positive (stress1Chunk_sound StressBatch1.ok9 5846 (by decide))⟩,
  ⟨5847, .support (SupportBatch21.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok1 (by rfl) (by rfl))⟩,
  ⟨5848, .support (SupportBatch21.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block86.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block86.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes86
