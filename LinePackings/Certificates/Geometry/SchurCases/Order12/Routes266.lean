module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block266
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes266
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15496, .support (SupportBatch56.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok0 (by rfl) (by rfl))⟩,
  ⟨15497, .support (SupportBatch56.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok0 (by rfl) (by rfl))⟩,
  ⟨15503, .support (SupportBatch56.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok1 (by rfl) (by rfl))⟩,
  ⟨15507, .support (SupportBatch56.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok1 (by rfl) (by rfl))⟩,
  ⟨15509, .support (SupportBatch56.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok1 (by rfl) (by rfl))⟩,
  ⟨15511, .support (SupportBatch56.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok1 (by rfl) (by rfl))⟩,
  ⟨15512, .support (SupportBatch56.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok2 (by rfl) (by rfl))⟩,
  ⟨15516, .support (SupportBatch56.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok2 (by rfl) (by rfl))⟩,
  ⟨15518, .support (SupportBatch56.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok2 (by rfl) (by rfl))⟩,
  ⟨15519, .support (SupportBatch56.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok2 (by rfl) (by rfl))⟩,
  ⟨15521, .support (SupportBatch56.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok3 (by rfl) (by rfl))⟩,
  ⟨15522, .support (SupportBatch56.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok3 (by rfl) (by rfl))⟩,
  ⟨15523, .support (SupportBatch56.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok3 (by rfl) (by rfl))⟩,
  ⟨15524, .support (SupportBatch56.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok3 (by rfl) (by rfl))⟩,
  ⟨15525, .support (SupportBatch56.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok4 (by rfl) (by rfl))⟩,
  ⟨15528, .support (SupportBatch56.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok4 (by rfl) (by rfl))⟩,
  ⟨15530, .support (SupportBatch56.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok4 (by rfl) (by rfl))⟩,
  ⟨15531, .support (SupportBatch56.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok4 (by rfl) (by rfl))⟩,
  ⟨15539, .support (SupportBatch56.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok5 (by rfl) (by rfl))⟩,
  ⟨15542, .support (SupportBatch56.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok5 (by rfl) (by rfl))⟩,
  ⟨15543, .support (SupportBatch56.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok6 (by rfl) (by rfl))⟩,
  ⟨15544, .support (SupportBatch56.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok6 (by rfl) (by rfl))⟩,
  ⟨15545, .support (SupportBatch56.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok6 (by rfl) (by rfl))⟩,
  ⟨15547, .support (SupportBatch56.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok6 (by rfl) (by rfl))⟩,
  ⟨15548, .support (SupportBatch56.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block266.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block266.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes266
