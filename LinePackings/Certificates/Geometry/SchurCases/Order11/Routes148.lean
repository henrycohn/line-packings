module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block148
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch44
public import LinePackings.Certificates.Cases.Order11.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes148
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨21302, .support (SupportBatch44.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok46 (by rfl) (by rfl))⟩,
  ⟨21304, .support (SupportBatch44.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok46 (by rfl) (by rfl))⟩,
  ⟨21316, .support (SupportBatch44.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok46 (by rfl) (by rfl))⟩,
  ⟨21317, .support (SupportBatch44.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok46 (by rfl) (by rfl))⟩,
  ⟨21319, .support (SupportBatch44.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok47 (by rfl) (by rfl))⟩,
  ⟨21320, .support (SupportBatch44.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok47 (by rfl) (by rfl))⟩,
  ⟨21321, .support (SupportBatch44.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok47 (by rfl) (by rfl))⟩,
  ⟨21343, .support (SupportBatch44.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok48 (by rfl) (by rfl))⟩,
  ⟨21345, .support (SupportBatch44.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok48 (by rfl) (by rfl))⟩,
  ⟨21346, .support (SupportBatch44.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok48 (by rfl) (by rfl))⟩,
  ⟨21348, .support (SupportBatch44.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok48 (by rfl) (by rfl))⟩,
  ⟨21353, .support (SupportBatch44.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok49 (by rfl) (by rfl))⟩,
  ⟨21354, .support (SupportBatch44.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok49 (by rfl) (by rfl))⟩,
  ⟨21356, .support (SupportBatch44.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok49 (by rfl) (by rfl))⟩,
  ⟨21357, .support (SupportBatch44.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok49 (by rfl) (by rfl))⟩,
  ⟨21358, .support (SupportBatch45.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok0 (by rfl) (by rfl))⟩,
  ⟨21360, .support (SupportBatch45.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok0 (by rfl) (by rfl))⟩,
  ⟨21361, .support (SupportBatch45.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok0 (by rfl) (by rfl))⟩,
  ⟨21363, .support (SupportBatch45.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok0 (by rfl) (by rfl))⟩,
  ⟨21365, .support (SupportBatch45.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok1 (by rfl) (by rfl))⟩,
  ⟨21402, .support (SupportBatch45.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok1 (by rfl) (by rfl))⟩,
  ⟨21404, .support (SupportBatch45.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok1 (by rfl) (by rfl))⟩,
  ⟨21405, .support (SupportBatch45.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok1 (by rfl) (by rfl))⟩,
  ⟨21408, .support (SupportBatch45.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok2 (by rfl) (by rfl))⟩,
  ⟨21409, .support (SupportBatch45.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok2 (by rfl) (by rfl))⟩,
  ⟨21411, .support (SupportBatch45.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok2 (by rfl) (by rfl))⟩,
  ⟨21419, .support (SupportBatch45.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok2 (by rfl) (by rfl))⟩,
  ⟨21420, .support (SupportBatch45.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok3 (by rfl) (by rfl))⟩,
  ⟨21422, .support (SupportBatch45.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok3 (by rfl) (by rfl))⟩,
  ⟨21423, .support (SupportBatch45.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok3 (by rfl) (by rfl))⟩,
  ⟨21424, .support (SupportBatch45.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok3 (by rfl) (by rfl))⟩,
  ⟨21425, .support (SupportBatch45.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok4 (by rfl) (by rfl))⟩,
  ⟨21426, .support (SupportBatch45.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok4 (by rfl) (by rfl))⟩,
  ⟨21428, .support (SupportBatch45.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok4 (by rfl) (by rfl))⟩,
  ⟨21429, .support (SupportBatch45.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block148.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block148.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes148
