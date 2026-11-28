module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block111
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes111
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16247, .support (SupportBatch35.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok10 (by rfl) (by rfl))⟩,
  ⟨16248, .support (SupportBatch35.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok11 (by rfl) (by rfl))⟩,
  ⟨16249, .support (SupportBatch35.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok11 (by rfl) (by rfl))⟩,
  ⟨16250, .support (SupportBatch35.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok11 (by rfl) (by rfl))⟩,
  ⟨16251, .support (SupportBatch35.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok11 (by rfl) (by rfl))⟩,
  ⟨16252, .support (SupportBatch35.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok12 (by rfl) (by rfl))⟩,
  ⟨16253, .support (SupportBatch35.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok12 (by rfl) (by rfl))⟩,
  ⟨16254, .support (SupportBatch35.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok12 (by rfl) (by rfl))⟩,
  ⟨16255, .support (SupportBatch35.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok12 (by rfl) (by rfl))⟩,
  ⟨16256, .support (SupportBatch35.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok13 (by rfl) (by rfl))⟩,
  ⟨16257, .support (SupportBatch35.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok13 (by rfl) (by rfl))⟩,
  ⟨16259, .support (SupportBatch35.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok13 (by rfl) (by rfl))⟩,
  ⟨16260, .support (SupportBatch35.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok13 (by rfl) (by rfl))⟩,
  ⟨16262, .support (SupportBatch35.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok14 (by rfl) (by rfl))⟩,
  ⟨16263, .support (SupportBatch35.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok14 (by rfl) (by rfl))⟩,
  ⟨16266, .support (SupportBatch35.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok14 (by rfl) (by rfl))⟩,
  ⟨16267, .support (SupportBatch35.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok14 (by rfl) (by rfl))⟩,
  ⟨16268, .support (SupportBatch35.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok15 (by rfl) (by rfl))⟩,
  ⟨16271, .support (SupportBatch35.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok15 (by rfl) (by rfl))⟩,
  ⟨16272, .support (SupportBatch35.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok15 (by rfl) (by rfl))⟩,
  ⟨16274, .support (SupportBatch35.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok15 (by rfl) (by rfl))⟩,
  ⟨16277, .support (SupportBatch35.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok16 (by rfl) (by rfl))⟩,
  ⟨16278, .support (SupportBatch35.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok16 (by rfl) (by rfl))⟩,
  ⟨16279, .support (SupportBatch35.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok16 (by rfl) (by rfl))⟩,
  ⟨16280, .support (SupportBatch35.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok16 (by rfl) (by rfl))⟩,
  ⟨16282, .support (SupportBatch35.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok17 (by rfl) (by rfl))⟩,
  ⟨16283, .support (SupportBatch35.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok17 (by rfl) (by rfl))⟩,
  ⟨16284, .support (SupportBatch35.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok17 (by rfl) (by rfl))⟩,
  ⟨16287, .support (SupportBatch35.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok17 (by rfl) (by rfl))⟩,
  ⟨16288, .support (SupportBatch35.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok18 (by rfl) (by rfl))⟩,
  ⟨16289, .support (SupportBatch35.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok18 (by rfl) (by rfl))⟩,
  ⟨16291, .support (SupportBatch35.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok18 (by rfl) (by rfl))⟩,
  ⟨16293, .support (SupportBatch35.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok18 (by rfl) (by rfl))⟩,
  ⟨16294, .support (SupportBatch35.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok19 (by rfl) (by rfl))⟩,
  ⟨16295, .support (SupportBatch35.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok19 (by rfl) (by rfl))⟩,
  ⟨16296, .support (SupportBatch35.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok19 (by rfl) (by rfl))⟩,
  ⟨16297, .support (SupportBatch35.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok19 (by rfl) (by rfl))⟩,
  ⟨16306, .support (SupportBatch35.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok20 (by rfl) (by rfl))⟩,
  ⟨16308, .support (SupportBatch35.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok20 (by rfl) (by rfl))⟩,
  ⟨16310, .support (SupportBatch35.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok20 (by rfl) (by rfl))⟩,
  ⟨16311, .support (SupportBatch35.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok20 (by rfl) (by rfl))⟩,
  ⟨16312, .support (SupportBatch35.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block111.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block111.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes111
