module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block84
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes84
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨10482, .support (SupportBatch9.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨10485, .support (SupportBatch9.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨10489, .support (SupportBatch9.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨10492, .support (SupportBatch9.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨10498, .support (SupportBatch9.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨10504, .support (SupportBatch9.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨10530, .support (SupportBatch9.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨10582, .support (SupportBatch9.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨10603, .support (SupportBatch9.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨10612, .support (SupportBatch9.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨10617, .support (SupportBatch9.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨10628, .support (SupportBatch9.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨10642, .support (SupportBatch9.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨10647, .support (SupportBatch9.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨10652, .support (SupportBatch9.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨10680, .support (SupportBatch9.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨10698, .support (SupportBatch9.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨10732, .support (SupportBatch9.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨10772, .support (SupportBatch9.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨10790, .support (SupportBatch9.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨10791, .support (SupportBatch9.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨10793, .support (SupportBatch9.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block84.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block84.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes84
