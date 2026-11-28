module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block135
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch31
public import LinePackings.Certificates.Cases.Order12.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes135
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8947, .support (SupportBatch31.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok44 (by rfl) (by rfl))⟩,
  ⟨8948, .support (SupportBatch31.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok45 (by rfl) (by rfl))⟩,
  ⟨8949, .support (SupportBatch31.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok45 (by rfl) (by rfl))⟩,
  ⟨8950, .support (SupportBatch31.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok45 (by rfl) (by rfl))⟩,
  ⟨8951, .support (SupportBatch31.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok45 (by rfl) (by rfl))⟩,
  ⟨8952, .support (SupportBatch31.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok46 (by rfl) (by rfl))⟩,
  ⟨8953, .support (SupportBatch31.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok46 (by rfl) (by rfl))⟩,
  ⟨8954, .support (SupportBatch31.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok46 (by rfl) (by rfl))⟩,
  ⟨8955, .support (SupportBatch31.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok46 (by rfl) (by rfl))⟩,
  ⟨8956, .support (SupportBatch31.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok47 (by rfl) (by rfl))⟩,
  ⟨8957, .support (SupportBatch31.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok47 (by rfl) (by rfl))⟩,
  ⟨8958, .support (SupportBatch31.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok47 (by rfl) (by rfl))⟩,
  ⟨8960, .support (SupportBatch31.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok47 (by rfl) (by rfl))⟩,
  ⟨8962, .support (SupportBatch31.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok48 (by rfl) (by rfl))⟩,
  ⟨8963, .support (SupportBatch31.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok48 (by rfl) (by rfl))⟩,
  ⟨8964, .support (SupportBatch31.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok48 (by rfl) (by rfl))⟩,
  ⟨8966, .support (SupportBatch31.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok48 (by rfl) (by rfl))⟩,
  ⟨8970, .support (SupportBatch31.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok49 (by rfl) (by rfl))⟩,
  ⟨8971, .support (SupportBatch31.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok49 (by rfl) (by rfl))⟩,
  ⟨8973, .support (SupportBatch31.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok49 (by rfl) (by rfl))⟩,
  ⟨8974, .support (SupportBatch31.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok49 (by rfl) (by rfl))⟩,
  ⟨8976, .support (SupportBatch32.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok0 (by rfl) (by rfl))⟩,
  ⟨8977, .support (SupportBatch32.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok0 (by rfl) (by rfl))⟩,
  ⟨8979, .support (SupportBatch32.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok0 (by rfl) (by rfl))⟩,
  ⟨8980, .support (SupportBatch32.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok0 (by rfl) (by rfl))⟩,
  ⟨8981, .positive (stress1Chunk_sound StressBatch2.ok5 8981 (by decide))⟩,
  ⟨8982, .support (SupportBatch32.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block135.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block135.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes135
