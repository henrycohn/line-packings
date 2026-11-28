module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block40
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes40
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨7468, .support (SupportBatch14.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok11 (by rfl) (by rfl))⟩,
  ⟨7473, .support (SupportBatch14.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok12 (by rfl) (by rfl))⟩,
  ⟨7475, .support (SupportBatch14.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok12 (by rfl) (by rfl))⟩,
  ⟨7476, .support (SupportBatch14.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok12 (by rfl) (by rfl))⟩,
  ⟨7478, .support (SupportBatch14.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok12 (by rfl) (by rfl))⟩,
  ⟨7485, .support (SupportBatch14.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok13 (by rfl) (by rfl))⟩,
  ⟨7486, .support (SupportBatch14.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok13 (by rfl) (by rfl))⟩,
  ⟨7487, .support (SupportBatch14.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok13 (by rfl) (by rfl))⟩,
  ⟨7488, .support (SupportBatch14.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok13 (by rfl) (by rfl))⟩,
  ⟨7491, .support (SupportBatch14.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok14 (by rfl) (by rfl))⟩,
  ⟨7492, .support (SupportBatch14.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok14 (by rfl) (by rfl))⟩,
  ⟨7494, .support (SupportBatch14.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok14 (by rfl) (by rfl))⟩,
  ⟨7505, .support (SupportBatch14.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok14 (by rfl) (by rfl))⟩,
  ⟨7517, .support (SupportBatch14.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok15 (by rfl) (by rfl))⟩,
  ⟨7520, .support (SupportBatch14.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok15 (by rfl) (by rfl))⟩,
  ⟨7525, .support (SupportBatch14.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok15 (by rfl) (by rfl))⟩,
  ⟨7528, .support (SupportBatch14.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok15 (by rfl) (by rfl))⟩,
  ⟨7529, .support (SupportBatch14.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok16 (by rfl) (by rfl))⟩,
  ⟨7531, .support (SupportBatch14.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok16 (by rfl) (by rfl))⟩,
  ⟨7532, .support (SupportBatch14.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok16 (by rfl) (by rfl))⟩,
  ⟨7534, .support (SupportBatch14.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok16 (by rfl) (by rfl))⟩,
  ⟨7535, .support (SupportBatch14.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok17 (by rfl) (by rfl))⟩,
  ⟨7536, .support (SupportBatch14.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok17 (by rfl) (by rfl))⟩,
  ⟨7537, .support (SupportBatch14.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok17 (by rfl) (by rfl))⟩,
  ⟨7538, .support (SupportBatch14.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok17 (by rfl) (by rfl))⟩,
  ⟨7539, .support (SupportBatch14.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok18 (by rfl) (by rfl))⟩,
  ⟨7541, .support (SupportBatch14.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok18 (by rfl) (by rfl))⟩,
  ⟨7547, .support (SupportBatch14.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok18 (by rfl) (by rfl))⟩,
  ⟨7548, .support (SupportBatch14.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok18 (by rfl) (by rfl))⟩,
  ⟨7549, .support (SupportBatch14.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok19 (by rfl) (by rfl))⟩,
  ⟨7550, .support (SupportBatch14.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok19 (by rfl) (by rfl))⟩,
  ⟨7551, .support (SupportBatch14.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok19 (by rfl) (by rfl))⟩,
  ⟨7552, .support (SupportBatch14.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok19 (by rfl) (by rfl))⟩,
  ⟨7553, .support (SupportBatch14.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok20 (by rfl) (by rfl))⟩,
  ⟨7554, .support (SupportBatch14.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok20 (by rfl) (by rfl))⟩,
  ⟨7555, .support (SupportBatch14.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok20 (by rfl) (by rfl))⟩,
  ⟨7556, .support (SupportBatch14.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok20 (by rfl) (by rfl))⟩,
  ⟨7558, .support (SupportBatch14.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok21 (by rfl) (by rfl))⟩,
  ⟨7561, .support (SupportBatch14.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok21 (by rfl) (by rfl))⟩,
  ⟨7562, .support (SupportBatch14.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok21 (by rfl) (by rfl))⟩,
  ⟨7563, .support (SupportBatch14.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok21 (by rfl) (by rfl))⟩,
  ⟨7564, .support (SupportBatch14.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok22 (by rfl) (by rfl))⟩,
  ⟨7565, .support (SupportBatch14.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok22 (by rfl) (by rfl))⟩,
  ⟨7566, .support (SupportBatch14.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok22 (by rfl) (by rfl))⟩,
  ⟨7568, .support (SupportBatch14.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok22 (by rfl) (by rfl))⟩,
  ⟨7569, .support (SupportBatch14.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok23 (by rfl) (by rfl))⟩,
  ⟨7570, .support (SupportBatch14.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok23 (by rfl) (by rfl))⟩,
  ⟨7571, .support (SupportBatch14.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok23 (by rfl) (by rfl))⟩,
  ⟨7580, .support (SupportBatch14.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok23 (by rfl) (by rfl))⟩,
  ⟨7586, .support (SupportBatch14.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok24 (by rfl) (by rfl))⟩,
  ⟨7587, .support (SupportBatch14.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block40.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block40.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes40
