module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block61
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch6
public import LinePackings.Certificates.Cases.Order10.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes61
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨4526, .support (SupportBatch6.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨4527, .support (SupportBatch6.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨4532, .support (SupportBatch6.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨4534, .support (SupportBatch6.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨4537, .support (SupportBatch6.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨4545, .support (SupportBatch6.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨4549, .support (SupportBatch6.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨4579, .support (SupportBatch6.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨4587, .support (SupportBatch6.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨4600, .support (SupportBatch6.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨4602, .support (SupportBatch6.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨4613, .support (SupportBatch6.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok48 (by rfl) (by rfl))⟩,
  ⟨4617, .support (SupportBatch6.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok48 (by rfl) (by rfl))⟩,
  ⟨4618, .support (SupportBatch6.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok48 (by rfl) (by rfl))⟩,
  ⟨4619, .support (SupportBatch6.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨4629, .support (SupportBatch6.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨4631, .support (SupportBatch6.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨4705, .support (SupportBatch7.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨4730, .support (SupportBatch7.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨4737, .support (SupportBatch7.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨4745, .support (SupportBatch7.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨4746, .support (SupportBatch7.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨4748, .support (SupportBatch7.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨4766, .support (SupportBatch7.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨4771, .support (SupportBatch7.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨4784, .support (SupportBatch7.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block61.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block61.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes61
