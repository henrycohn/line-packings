module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block111
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch26

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes111
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7446, .support (SupportBatch26.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok29 (by rfl) (by rfl))⟩,
  ⟨7447, .support (SupportBatch26.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok29 (by rfl) (by rfl))⟩,
  ⟨7448, .support (SupportBatch26.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok29 (by rfl) (by rfl))⟩,
  ⟨7449, .support (SupportBatch26.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok30 (by rfl) (by rfl))⟩,
  ⟨7450, .support (SupportBatch26.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok30 (by rfl) (by rfl))⟩,
  ⟨7451, .support (SupportBatch26.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok30 (by rfl) (by rfl))⟩,
  ⟨7452, .support (SupportBatch26.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok30 (by rfl) (by rfl))⟩,
  ⟨7453, .support (SupportBatch26.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok31 (by rfl) (by rfl))⟩,
  ⟨7454, .positive (stress1Chunk_sound StressBatch1.ok13 7454 (by decide))⟩,
  ⟨7455, .support (SupportBatch26.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok31 (by rfl) (by rfl))⟩,
  ⟨7456, .support (SupportBatch26.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok31 (by rfl) (by rfl))⟩,
  ⟨7457, .support (SupportBatch26.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok31 (by rfl) (by rfl))⟩,
  ⟨7458, .support (SupportBatch26.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok32 (by rfl) (by rfl))⟩,
  ⟨7459, .support (SupportBatch26.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok32 (by rfl) (by rfl))⟩,
  ⟨7460, .support (SupportBatch26.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok32 (by rfl) (by rfl))⟩,
  ⟨7461, .support (SupportBatch26.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok32 (by rfl) (by rfl))⟩,
  ⟨7462, .support (SupportBatch26.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok33 (by rfl) (by rfl))⟩,
  ⟨7464, .support (SupportBatch26.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok33 (by rfl) (by rfl))⟩,
  ⟨7465, .support (SupportBatch26.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok33 (by rfl) (by rfl))⟩,
  ⟨7471, .support (SupportBatch26.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok33 (by rfl) (by rfl))⟩,
  ⟨7472, .support (SupportBatch26.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok34 (by rfl) (by rfl))⟩,
  ⟨7475, .support (SupportBatch26.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok34 (by rfl) (by rfl))⟩,
  ⟨7476, .support (SupportBatch26.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok34 (by rfl) (by rfl))⟩,
  ⟨7477, .support (SupportBatch26.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok34 (by rfl) (by rfl))⟩,
  ⟨7478, .support (SupportBatch26.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok35 (by rfl) (by rfl))⟩,
  ⟨7479, .support (SupportBatch26.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok35 (by rfl) (by rfl))⟩,
  ⟨7481, .support (SupportBatch26.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok35 (by rfl) (by rfl))⟩,
  ⟨7483, .support (SupportBatch26.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok35 (by rfl) (by rfl))⟩,
  ⟨7484, .support (SupportBatch26.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok36 (by rfl) (by rfl))⟩,
  ⟨7486, .support (SupportBatch26.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok36 (by rfl) (by rfl))⟩,
  ⟨7487, .support (SupportBatch26.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok36 (by rfl) (by rfl))⟩,
  ⟨7488, .support (SupportBatch26.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok36 (by rfl) (by rfl))⟩,
  ⟨7489, .support (SupportBatch26.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok37 (by rfl) (by rfl))⟩,
  ⟨7490, .support (SupportBatch26.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok37 (by rfl) (by rfl))⟩,
  ⟨7491, .support (SupportBatch26.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok37 (by rfl) (by rfl))⟩,
  ⟨7492, .support (SupportBatch26.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok37 (by rfl) (by rfl))⟩,
  ⟨7494, .support (SupportBatch26.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok38 (by rfl) (by rfl))⟩,
  ⟨7495, .support (SupportBatch26.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok38 (by rfl) (by rfl))⟩,
  ⟨7496, .support (SupportBatch26.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok38 (by rfl) (by rfl))⟩,
  ⟨7497, .support (SupportBatch26.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok38 (by rfl) (by rfl))⟩,
  ⟨7498, .support (SupportBatch26.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok39 (by rfl) (by rfl))⟩,
  ⟨7499, .support (SupportBatch26.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok39 (by rfl) (by rfl))⟩,
  ⟨7500, .support (SupportBatch26.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok39 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block111.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block111.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes111
