module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block165
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes165
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10180, .support (SupportBatch36.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok40 (by rfl) (by rfl))⟩,
  ⟨10181, .support (SupportBatch36.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok41 (by rfl) (by rfl))⟩,
  ⟨10182, .support (SupportBatch36.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok41 (by rfl) (by rfl))⟩,
  ⟨10183, .support (SupportBatch36.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok41 (by rfl) (by rfl))⟩,
  ⟨10184, .support (SupportBatch36.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok41 (by rfl) (by rfl))⟩,
  ⟨10185, .positive (stress1Chunk_sound StressBatch2.ok7 10185 (by decide))⟩,
  ⟨10186, .support (SupportBatch36.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok42 (by rfl) (by rfl))⟩,
  ⟨10187, .positive (stress1Chunk_sound StressBatch2.ok7 10187 (by decide))⟩,
  ⟨10188, .support (SupportBatch36.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok42 (by rfl) (by rfl))⟩,
  ⟨10189, .support (SupportBatch36.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok42 (by rfl) (by rfl))⟩,
  ⟨10190, .support (SupportBatch36.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok42 (by rfl) (by rfl))⟩,
  ⟨10191, .support (SupportBatch36.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok43 (by rfl) (by rfl))⟩,
  ⟨10192, .support (SupportBatch36.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok43 (by rfl) (by rfl))⟩,
  ⟨10193, .support (SupportBatch36.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok43 (by rfl) (by rfl))⟩,
  ⟨10194, .support (SupportBatch36.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok43 (by rfl) (by rfl))⟩,
  ⟨10195, .support (SupportBatch36.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok44 (by rfl) (by rfl))⟩,
  ⟨10196, .support (SupportBatch36.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok44 (by rfl) (by rfl))⟩,
  ⟨10197, .support (SupportBatch36.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok44 (by rfl) (by rfl))⟩,
  ⟨10199, .support (SupportBatch36.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok44 (by rfl) (by rfl))⟩,
  ⟨10200, .support (SupportBatch36.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok45 (by rfl) (by rfl))⟩,
  ⟨10201, .support (SupportBatch36.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok45 (by rfl) (by rfl))⟩,
  ⟨10202, .support (SupportBatch36.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok45 (by rfl) (by rfl))⟩,
  ⟨10203, .support (SupportBatch36.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok45 (by rfl) (by rfl))⟩,
  ⟨10204, .support (SupportBatch36.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok46 (by rfl) (by rfl))⟩,
  ⟨10205, .support (SupportBatch36.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok46 (by rfl) (by rfl))⟩,
  ⟨10206, .support (SupportBatch36.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok46 (by rfl) (by rfl))⟩,
  ⟨10208, .support (SupportBatch36.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok46 (by rfl) (by rfl))⟩,
  ⟨10209, .support (SupportBatch36.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block165.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block165.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes165
