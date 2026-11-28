module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block124
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch29
public import LinePackings.Certificates.Cases.Order12.SupportBatch30

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes124
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8455, .support (SupportBatch29.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok45 (by rfl) (by rfl))⟩,
  ⟨8456, .support (SupportBatch29.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok45 (by rfl) (by rfl))⟩,
  ⟨8458, .support (SupportBatch29.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok45 (by rfl) (by rfl))⟩,
  ⟨8459, .support (SupportBatch29.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok45 (by rfl) (by rfl))⟩,
  ⟨8460, .support (SupportBatch29.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok46 (by rfl) (by rfl))⟩,
  ⟨8461, .support (SupportBatch29.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok46 (by rfl) (by rfl))⟩,
  ⟨8462, .support (SupportBatch29.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok46 (by rfl) (by rfl))⟩,
  ⟨8463, .support (SupportBatch29.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok46 (by rfl) (by rfl))⟩,
  ⟨8465, .support (SupportBatch29.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok47 (by rfl) (by rfl))⟩,
  ⟨8466, .support (SupportBatch29.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok47 (by rfl) (by rfl))⟩,
  ⟨8467, .support (SupportBatch29.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok47 (by rfl) (by rfl))⟩,
  ⟨8468, .support (SupportBatch29.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok47 (by rfl) (by rfl))⟩,
  ⟨8469, .support (SupportBatch29.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok48 (by rfl) (by rfl))⟩,
  ⟨8470, .positive (stress1Chunk_sound StressBatch2.ok4 8470 (by decide))⟩,
  ⟨8471, .support (SupportBatch29.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok48 (by rfl) (by rfl))⟩,
  ⟨8472, .support (SupportBatch29.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok48 (by rfl) (by rfl))⟩,
  ⟨8473, .support (SupportBatch29.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok48 (by rfl) (by rfl))⟩,
  ⟨8474, .support (SupportBatch29.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok49 (by rfl) (by rfl))⟩,
  ⟨8475, .support (SupportBatch29.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok49 (by rfl) (by rfl))⟩,
  ⟨8477, .support (SupportBatch29.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok49 (by rfl) (by rfl))⟩,
  ⟨8478, .support (SupportBatch29.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok49 (by rfl) (by rfl))⟩,
  ⟨8480, .support (SupportBatch30.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok0 (by rfl) (by rfl))⟩,
  ⟨8484, .support (SupportBatch30.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok0 (by rfl) (by rfl))⟩,
  ⟨8485, .support (SupportBatch30.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok0 (by rfl) (by rfl))⟩,
  ⟨8486, .support (SupportBatch30.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok0 (by rfl) (by rfl))⟩,
  ⟨8487, .support (SupportBatch30.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok1 (by rfl) (by rfl))⟩,
  ⟨8488, .support (SupportBatch30.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok1 (by rfl) (by rfl))⟩,
  ⟨8490, .support (SupportBatch30.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok1 (by rfl) (by rfl))⟩,
  ⟨8491, .support (SupportBatch30.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok1 (by rfl) (by rfl))⟩,
  ⟨8492, .support (SupportBatch30.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok2 (by rfl) (by rfl))⟩,
  ⟨8493, .support (SupportBatch30.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok2 (by rfl) (by rfl))⟩,
  ⟨8494, .support (SupportBatch30.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok2 (by rfl) (by rfl))⟩,
  ⟨8495, .support (SupportBatch30.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block124.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block124.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes124
