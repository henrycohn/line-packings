module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block259
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes259
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨15117, .support (SupportBatch54.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok30 (by rfl) (by rfl))⟩,
  ⟨15118, .support (SupportBatch54.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok31 (by rfl) (by rfl))⟩,
  ⟨15120, .support (SupportBatch54.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok31 (by rfl) (by rfl))⟩,
  ⟨15121, .support (SupportBatch54.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok31 (by rfl) (by rfl))⟩,
  ⟨15122, .support (SupportBatch54.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok31 (by rfl) (by rfl))⟩,
  ⟨15123, .support (SupportBatch54.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok32 (by rfl) (by rfl))⟩,
  ⟨15124, .support (SupportBatch54.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok32 (by rfl) (by rfl))⟩,
  ⟨15125, .support (SupportBatch54.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok32 (by rfl) (by rfl))⟩,
  ⟨15126, .support (SupportBatch54.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok32 (by rfl) (by rfl))⟩,
  ⟨15127, .support (SupportBatch54.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok33 (by rfl) (by rfl))⟩,
  ⟨15129, .support (SupportBatch54.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok33 (by rfl) (by rfl))⟩,
  ⟨15131, .support (SupportBatch54.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok33 (by rfl) (by rfl))⟩,
  ⟨15132, .support (SupportBatch54.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok33 (by rfl) (by rfl))⟩,
  ⟨15133, .support (SupportBatch54.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok34 (by rfl) (by rfl))⟩,
  ⟨15135, .support (SupportBatch54.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok34 (by rfl) (by rfl))⟩,
  ⟨15136, .support (SupportBatch54.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok34 (by rfl) (by rfl))⟩,
  ⟨15143, .support (SupportBatch54.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok36 (by rfl) (by rfl))⟩,
  ⟨15144, .support (SupportBatch54.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok36 (by rfl) (by rfl))⟩,
  ⟨15146, .support (SupportBatch54.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok36 (by rfl) (by rfl))⟩,
  ⟨15157, .support (SupportBatch54.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok37 (by rfl) (by rfl))⟩,
  ⟨15161, .support (SupportBatch54.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok37 (by rfl) (by rfl))⟩,
  ⟨15162, .support (SupportBatch54.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok37 (by rfl) (by rfl))⟩,
  ⟨15164, .support (SupportBatch54.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok38 (by rfl) (by rfl))⟩,
  ⟨15165, .support (SupportBatch54.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block259.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block259.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes259
