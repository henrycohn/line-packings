module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block104
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch24
public import LinePackings.Certificates.Cases.Order12.SupportBatch25

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes104
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6943, .support (SupportBatch24.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok38 (by rfl) (by rfl))⟩,
  ⟨6945, .support (SupportBatch24.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok38 (by rfl) (by rfl))⟩,
  ⟨6946, .support (SupportBatch24.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok38 (by rfl) (by rfl))⟩,
  ⟨6947, .support (SupportBatch24.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok39 (by rfl) (by rfl))⟩,
  ⟨6948, .support (SupportBatch24.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok39 (by rfl) (by rfl))⟩,
  ⟨6949, .support (SupportBatch24.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok39 (by rfl) (by rfl))⟩,
  ⟨6950, .support (SupportBatch24.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok39 (by rfl) (by rfl))⟩,
  ⟨6951, .support (SupportBatch24.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok40 (by rfl) (by rfl))⟩,
  ⟨6959, .support (SupportBatch24.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok40 (by rfl) (by rfl))⟩,
  ⟨6962, .support (SupportBatch24.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok40 (by rfl) (by rfl))⟩,
  ⟨6963, .support (SupportBatch24.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok40 (by rfl) (by rfl))⟩,
  ⟨6965, .support (SupportBatch24.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok41 (by rfl) (by rfl))⟩,
  ⟨6967, .support (SupportBatch24.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok41 (by rfl) (by rfl))⟩,
  ⟨6968, .support (SupportBatch24.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok41 (by rfl) (by rfl))⟩,
  ⟨6976, .support (SupportBatch24.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok41 (by rfl) (by rfl))⟩,
  ⟨6977, .support (SupportBatch24.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok42 (by rfl) (by rfl))⟩,
  ⟨6983, .positive (stress1Chunk_sound StressBatch1.ok12 6983 (by decide))⟩,
  ⟨6984, .support (SupportBatch24.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok43 (by rfl) (by rfl))⟩,
  ⟨6988, .support (SupportBatch24.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok44 (by rfl) (by rfl))⟩,
  ⟨6989, .support (SupportBatch24.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok44 (by rfl) (by rfl))⟩,
  ⟨6990, .support (SupportBatch24.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok44 (by rfl) (by rfl))⟩,
  ⟨6996, .support (SupportBatch24.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok45 (by rfl) (by rfl))⟩,
  ⟨6997, .support (SupportBatch24.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok46 (by rfl) (by rfl))⟩,
  ⟨6998, .support (SupportBatch24.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok46 (by rfl) (by rfl))⟩,
  ⟨7005, .support (SupportBatch24.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok47 (by rfl) (by rfl))⟩,
  ⟨7006, .support (SupportBatch24.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok47 (by rfl) (by rfl))⟩,
  ⟨7007, .support (SupportBatch24.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok48 (by rfl) (by rfl))⟩,
  ⟨7008, .support (SupportBatch24.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok48 (by rfl) (by rfl))⟩,
  ⟨7012, .support (SupportBatch24.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok49 (by rfl) (by rfl))⟩,
  ⟨7013, .support (SupportBatch24.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok49 (by rfl) (by rfl))⟩,
  ⟨7014, .support (SupportBatch24.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok49 (by rfl) (by rfl))⟩,
  ⟨7017, .support (SupportBatch25.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok0 (by rfl) (by rfl))⟩,
  ⟨7018, .support (SupportBatch25.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok0 (by rfl) (by rfl))⟩,
  ⟨7022, .support (SupportBatch25.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok1 (by rfl) (by rfl))⟩,
  ⟨7023, .positive (stress1Chunk_sound StressBatch1.ok12 7023 (by decide))⟩,
  ⟨7024, .support (SupportBatch25.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok2 (by rfl) (by rfl))⟩,
  ⟨7025, .support (SupportBatch25.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok2 (by rfl) (by rfl))⟩,
  ⟨7028, .support (SupportBatch25.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok2 (by rfl) (by rfl))⟩,
  ⟨7031, .support (SupportBatch25.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok3 (by rfl) (by rfl))⟩,
  ⟨7032, .positive (stress1Chunk_sound StressBatch1.ok12 7032 (by decide))⟩,
  ⟨7033, .support (SupportBatch25.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok3 (by rfl) (by rfl))⟩,
  ⟨7034, .support (SupportBatch25.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok3 (by rfl) (by rfl))⟩,
  ⟨7035, .support (SupportBatch25.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok4 (by rfl) (by rfl))⟩,
  ⟨7037, .support (SupportBatch25.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok4 (by rfl) (by rfl))⟩,
  ⟨7038, .support (SupportBatch25.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok4 (by rfl) (by rfl))⟩,
  ⟨7039, .support (SupportBatch25.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok4 (by rfl) (by rfl))⟩,
  ⟨7040, .support (SupportBatch25.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok5 (by rfl) (by rfl))⟩,
  ⟨7041, .support (SupportBatch25.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok5 (by rfl) (by rfl))⟩,
  ⟨7042, .support (SupportBatch25.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block104.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block104.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes104
