module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block219
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch46
public import LinePackings.Certificates.Cases.Order12.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes219
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12662, .support (SupportBatch46.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok46 (by rfl) (by rfl))⟩,
  ⟨12663, .support (SupportBatch46.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok46 (by rfl) (by rfl))⟩,
  ⟨12664, .support (SupportBatch46.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok46 (by rfl) (by rfl))⟩,
  ⟨12665, .support (SupportBatch46.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok47 (by rfl) (by rfl))⟩,
  ⟨12666, .support (SupportBatch46.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok47 (by rfl) (by rfl))⟩,
  ⟨12667, .support (SupportBatch46.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok47 (by rfl) (by rfl))⟩,
  ⟨12669, .support (SupportBatch46.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok47 (by rfl) (by rfl))⟩,
  ⟨12670, .support (SupportBatch46.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok48 (by rfl) (by rfl))⟩,
  ⟨12671, .support (SupportBatch46.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok48 (by rfl) (by rfl))⟩,
  ⟨12672, .support (SupportBatch46.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok48 (by rfl) (by rfl))⟩,
  ⟨12673, .support (SupportBatch46.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok48 (by rfl) (by rfl))⟩,
  ⟨12675, .support (SupportBatch46.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok49 (by rfl) (by rfl))⟩,
  ⟨12676, .support (SupportBatch46.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok49 (by rfl) (by rfl))⟩,
  ⟨12677, .support (SupportBatch46.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok49 (by rfl) (by rfl))⟩,
  ⟨12679, .support (SupportBatch46.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok49 (by rfl) (by rfl))⟩,
  ⟨12680, .support (SupportBatch47.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok0 (by rfl) (by rfl))⟩,
  ⟨12681, .support (SupportBatch47.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok0 (by rfl) (by rfl))⟩,
  ⟨12682, .support (SupportBatch47.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok0 (by rfl) (by rfl))⟩,
  ⟨12683, .support (SupportBatch47.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok0 (by rfl) (by rfl))⟩,
  ⟨12684, .support (SupportBatch47.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok1 (by rfl) (by rfl))⟩,
  ⟨12685, .support (SupportBatch47.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block219.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block219.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes219
