module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block281
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch58
public import LinePackings.Certificates.Cases.Order12.SupportBatch59

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes281
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16417, .support (SupportBatch58.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok44 (by rfl) (by rfl))⟩,
  ⟨16418, .support (SupportBatch58.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok44 (by rfl) (by rfl))⟩,
  ⟨16419, .support (SupportBatch58.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok44 (by rfl) (by rfl))⟩,
  ⟨16420, .support (SupportBatch58.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok44 (by rfl) (by rfl))⟩,
  ⟨16422, .support (SupportBatch58.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok45 (by rfl) (by rfl))⟩,
  ⟨16423, .support (SupportBatch58.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok45 (by rfl) (by rfl))⟩,
  ⟨16425, .support (SupportBatch58.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok45 (by rfl) (by rfl))⟩,
  ⟨16426, .support (SupportBatch58.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok45 (by rfl) (by rfl))⟩,
  ⟨16429, .support (SupportBatch58.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok46 (by rfl) (by rfl))⟩,
  ⟨16432, .support (SupportBatch58.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok46 (by rfl) (by rfl))⟩,
  ⟨16433, .support (SupportBatch58.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok46 (by rfl) (by rfl))⟩,
  ⟨16435, .support (SupportBatch58.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok46 (by rfl) (by rfl))⟩,
  ⟨16436, .support (SupportBatch58.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok47 (by rfl) (by rfl))⟩,
  ⟨16437, .support (SupportBatch58.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok47 (by rfl) (by rfl))⟩,
  ⟨16440, .support (SupportBatch59.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok0 (by rfl) (by rfl))⟩,
  ⟨16442, .support (SupportBatch59.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok0 (by rfl) (by rfl))⟩,
  ⟨16443, .support (SupportBatch59.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok0 (by rfl) (by rfl))⟩,
  ⟨16444, .support (SupportBatch59.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok1 (by rfl) (by rfl))⟩,
  ⟨16445, .support (SupportBatch59.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok1 (by rfl) (by rfl))⟩,
  ⟨16446, .support (SupportBatch59.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok1 (by rfl) (by rfl))⟩,
  ⟨16447, .support (SupportBatch59.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok1 (by rfl) (by rfl))⟩,
  ⟨16449, .support (SupportBatch59.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok2 (by rfl) (by rfl))⟩,
  ⟨16451, .support (SupportBatch59.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok2 (by rfl) (by rfl))⟩,
  ⟨16456, .support (SupportBatch59.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok3 (by rfl) (by rfl))⟩,
  ⟨16458, .support (SupportBatch59.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok3 (by rfl) (by rfl))⟩,
  ⟨16464, .support (SupportBatch59.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok3 (by rfl) (by rfl))⟩,
  ⟨16468, .support (SupportBatch59.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok4 (by rfl) (by rfl))⟩,
  ⟨16471, .support (SupportBatch59.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok4 (by rfl) (by rfl))⟩,
  ⟨16477, .support (SupportBatch59.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok5 (by rfl) (by rfl))⟩,
  ⟨16478, .support (SupportBatch59.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block281.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block281.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes281
