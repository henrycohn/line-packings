module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block213
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch45
public import LinePackings.Certificates.Cases.Order12.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes213
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12404, .support (SupportBatch45.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok43 (by rfl) (by rfl))⟩,
  ⟨12405, .support (SupportBatch45.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok43 (by rfl) (by rfl))⟩,
  ⟨12406, .support (SupportBatch45.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok43 (by rfl) (by rfl))⟩,
  ⟨12407, .support (SupportBatch45.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok43 (by rfl) (by rfl))⟩,
  ⟨12408, .support (SupportBatch45.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok44 (by rfl) (by rfl))⟩,
  ⟨12409, .support (SupportBatch45.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok44 (by rfl) (by rfl))⟩,
  ⟨12411, .support (SupportBatch45.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok44 (by rfl) (by rfl))⟩,
  ⟨12417, .support (SupportBatch45.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok46 (by rfl) (by rfl))⟩,
  ⟨12418, .support (SupportBatch45.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok46 (by rfl) (by rfl))⟩,
  ⟨12420, .support (SupportBatch45.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok46 (by rfl) (by rfl))⟩,
  ⟨12421, .support (SupportBatch45.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok46 (by rfl) (by rfl))⟩,
  ⟨12422, .support (SupportBatch45.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok47 (by rfl) (by rfl))⟩,
  ⟨12423, .support (SupportBatch45.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok47 (by rfl) (by rfl))⟩,
  ⟨12424, .support (SupportBatch45.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok47 (by rfl) (by rfl))⟩,
  ⟨12425, .support (SupportBatch45.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok47 (by rfl) (by rfl))⟩,
  ⟨12426, .support (SupportBatch45.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok48 (by rfl) (by rfl))⟩,
  ⟨12432, .support (SupportBatch45.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok49 (by rfl) (by rfl))⟩,
  ⟨12433, .support (SupportBatch45.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok49 (by rfl) (by rfl))⟩,
  ⟨12434, .support (SupportBatch46.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok0 (by rfl) (by rfl))⟩,
  ⟨12435, .support (SupportBatch46.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok0 (by rfl) (by rfl))⟩,
  ⟨12440, .support (SupportBatch46.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block213.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block213.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes213
