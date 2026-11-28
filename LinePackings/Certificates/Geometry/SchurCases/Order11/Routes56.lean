module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block56
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch19

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes56
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10169, .support (SupportBatch19.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok11 (by rfl) (by rfl))⟩,
  ⟨10170, .support (SupportBatch19.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok11 (by rfl) (by rfl))⟩,
  ⟨10171, .support (SupportBatch19.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok11 (by rfl) (by rfl))⟩,
  ⟨10172, .support (SupportBatch19.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok12 (by rfl) (by rfl))⟩,
  ⟨10173, .support (SupportBatch19.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok12 (by rfl) (by rfl))⟩,
  ⟨10174, .support (SupportBatch19.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok12 (by rfl) (by rfl))⟩,
  ⟨10175, .support (SupportBatch19.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok12 (by rfl) (by rfl))⟩,
  ⟨10178, .support (SupportBatch19.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok13 (by rfl) (by rfl))⟩,
  ⟨10180, .support (SupportBatch19.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok13 (by rfl) (by rfl))⟩,
  ⟨10181, .support (SupportBatch19.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok13 (by rfl) (by rfl))⟩,
  ⟨10182, .support (SupportBatch19.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok13 (by rfl) (by rfl))⟩,
  ⟨10187, .support (SupportBatch19.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok14 (by rfl) (by rfl))⟩,
  ⟨10188, .support (SupportBatch19.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok14 (by rfl) (by rfl))⟩,
  ⟨10191, .support (SupportBatch19.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok14 (by rfl) (by rfl))⟩,
  ⟨10193, .support (SupportBatch19.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok14 (by rfl) (by rfl))⟩,
  ⟨10194, .support (SupportBatch19.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok15 (by rfl) (by rfl))⟩,
  ⟨10195, .support (SupportBatch19.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok15 (by rfl) (by rfl))⟩,
  ⟨10196, .support (SupportBatch19.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok15 (by rfl) (by rfl))⟩,
  ⟨10197, .support (SupportBatch19.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok15 (by rfl) (by rfl))⟩,
  ⟨10198, .support (SupportBatch19.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok16 (by rfl) (by rfl))⟩,
  ⟨10199, .support (SupportBatch19.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok16 (by rfl) (by rfl))⟩,
  ⟨10201, .support (SupportBatch19.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok16 (by rfl) (by rfl))⟩,
  ⟨10204, .support (SupportBatch19.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok17 (by rfl) (by rfl))⟩,
  ⟨10206, .support (SupportBatch19.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok17 (by rfl) (by rfl))⟩,
  ⟨10208, .support (SupportBatch19.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok17 (by rfl) (by rfl))⟩,
  ⟨10210, .support (SupportBatch19.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok17 (by rfl) (by rfl))⟩,
  ⟨10211, .support (SupportBatch19.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok18 (by rfl) (by rfl))⟩,
  ⟨10213, .support (SupportBatch19.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok18 (by rfl) (by rfl))⟩,
  ⟨10215, .support (SupportBatch19.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok18 (by rfl) (by rfl))⟩,
  ⟨10217, .support (SupportBatch19.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok18 (by rfl) (by rfl))⟩,
  ⟨10225, .support (SupportBatch19.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok19 (by rfl) (by rfl))⟩,
  ⟨10226, .support (SupportBatch19.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok19 (by rfl) (by rfl))⟩,
  ⟨10228, .support (SupportBatch19.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok19 (by rfl) (by rfl))⟩,
  ⟨10231, .support (SupportBatch19.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok19 (by rfl) (by rfl))⟩,
  ⟨10232, .support (SupportBatch19.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok20 (by rfl) (by rfl))⟩,
  ⟨10233, .support (SupportBatch19.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok20 (by rfl) (by rfl))⟩,
  ⟨10234, .support (SupportBatch19.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok20 (by rfl) (by rfl))⟩,
  ⟨10236, .support (SupportBatch19.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok21 (by rfl) (by rfl))⟩,
  ⟨10237, .support (SupportBatch19.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok21 (by rfl) (by rfl))⟩,
  ⟨10238, .support (SupportBatch19.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok21 (by rfl) (by rfl))⟩,
  ⟨10239, .support (SupportBatch19.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok21 (by rfl) (by rfl))⟩,
  ⟨10240, .support (SupportBatch19.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok22 (by rfl) (by rfl))⟩,
  ⟨10241, .support (SupportBatch19.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok22 (by rfl) (by rfl))⟩,
  ⟨10242, .support (SupportBatch19.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok22 (by rfl) (by rfl))⟩,
  ⟨10243, .support (SupportBatch19.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok22 (by rfl) (by rfl))⟩,
  ⟨10244, .support (SupportBatch19.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok23 (by rfl) (by rfl))⟩,
  ⟨10246, .support (SupportBatch19.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block56.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block56.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes56
