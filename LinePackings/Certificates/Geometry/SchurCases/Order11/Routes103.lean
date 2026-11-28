module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block103
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes103
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15667, .support (SupportBatch33.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok11 (by rfl) (by rfl))⟩,
  ⟨15668, .support (SupportBatch33.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok11 (by rfl) (by rfl))⟩,
  ⟨15669, .support (SupportBatch33.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok11 (by rfl) (by rfl))⟩,
  ⟨15671, .support (SupportBatch33.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok12 (by rfl) (by rfl))⟩,
  ⟨15672, .support (SupportBatch33.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok12 (by rfl) (by rfl))⟩,
  ⟨15673, .support (SupportBatch33.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok12 (by rfl) (by rfl))⟩,
  ⟨15675, .support (SupportBatch33.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok12 (by rfl) (by rfl))⟩,
  ⟨15677, .support (SupportBatch33.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok13 (by rfl) (by rfl))⟩,
  ⟨15682, .support (SupportBatch33.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok13 (by rfl) (by rfl))⟩,
  ⟨15683, .support (SupportBatch33.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok13 (by rfl) (by rfl))⟩,
  ⟨15684, .support (SupportBatch33.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok13 (by rfl) (by rfl))⟩,
  ⟨15685, .support (SupportBatch33.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok14 (by rfl) (by rfl))⟩,
  ⟨15687, .support (SupportBatch33.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok14 (by rfl) (by rfl))⟩,
  ⟨15688, .support (SupportBatch33.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok14 (by rfl) (by rfl))⟩,
  ⟨15689, .support (SupportBatch33.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok14 (by rfl) (by rfl))⟩,
  ⟨15690, .support (SupportBatch33.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok15 (by rfl) (by rfl))⟩,
  ⟨15691, .support (SupportBatch33.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok15 (by rfl) (by rfl))⟩,
  ⟨15693, .support (SupportBatch33.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok15 (by rfl) (by rfl))⟩,
  ⟨15694, .support (SupportBatch33.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok15 (by rfl) (by rfl))⟩,
  ⟨15696, .support (SupportBatch33.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok16 (by rfl) (by rfl))⟩,
  ⟨15697, .support (SupportBatch33.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok16 (by rfl) (by rfl))⟩,
  ⟨15698, .support (SupportBatch33.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok16 (by rfl) (by rfl))⟩,
  ⟨15699, .support (SupportBatch33.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok16 (by rfl) (by rfl))⟩,
  ⟨15700, .support (SupportBatch33.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok17 (by rfl) (by rfl))⟩,
  ⟨15701, .support (SupportBatch33.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok17 (by rfl) (by rfl))⟩,
  ⟨15702, .support (SupportBatch33.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok17 (by rfl) (by rfl))⟩,
  ⟨15703, .support (SupportBatch33.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok17 (by rfl) (by rfl))⟩,
  ⟨15704, .support (SupportBatch33.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok18 (by rfl) (by rfl))⟩,
  ⟨15705, .support (SupportBatch33.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok18 (by rfl) (by rfl))⟩,
  ⟨15706, .support (SupportBatch33.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok18 (by rfl) (by rfl))⟩,
  ⟨15707, .support (SupportBatch33.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok18 (by rfl) (by rfl))⟩,
  ⟨15708, .support (SupportBatch33.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok19 (by rfl) (by rfl))⟩,
  ⟨15711, .support (SupportBatch33.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok19 (by rfl) (by rfl))⟩,
  ⟨15712, .support (SupportBatch33.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok19 (by rfl) (by rfl))⟩,
  ⟨15713, .support (SupportBatch33.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok19 (by rfl) (by rfl))⟩,
  ⟨15714, .support (SupportBatch33.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok20 (by rfl) (by rfl))⟩,
  ⟨15715, .support (SupportBatch33.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok20 (by rfl) (by rfl))⟩,
  ⟨15717, .support (SupportBatch33.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok20 (by rfl) (by rfl))⟩,
  ⟨15719, .support (SupportBatch33.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok20 (by rfl) (by rfl))⟩,
  ⟨15720, .support (SupportBatch33.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok21 (by rfl) (by rfl))⟩,
  ⟨15722, .support (SupportBatch33.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok21 (by rfl) (by rfl))⟩,
  ⟨15723, .support (SupportBatch33.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block103.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block103.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes103
