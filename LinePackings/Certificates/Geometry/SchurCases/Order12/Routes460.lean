module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block460
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch91

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes460
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨28356, .support (SupportBatch91.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok9 (by rfl) (by rfl))⟩,
  ⟨28362, .support (SupportBatch91.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok10 (by rfl) (by rfl))⟩,
  ⟨28367, .support (SupportBatch91.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok10 (by rfl) (by rfl))⟩,
  ⟨28368, .support (SupportBatch91.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok10 (by rfl) (by rfl))⟩,
  ⟨28370, .support (SupportBatch91.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok11 (by rfl) (by rfl))⟩,
  ⟨28371, .support (SupportBatch91.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok11 (by rfl) (by rfl))⟩,
  ⟨28380, .support (SupportBatch91.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok11 (by rfl) (by rfl))⟩,
  ⟨28384, .support (SupportBatch91.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok12 (by rfl) (by rfl))⟩,
  ⟨28398, .support (SupportBatch91.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok13 (by rfl) (by rfl))⟩,
  ⟨28400, .support (SupportBatch91.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok13 (by rfl) (by rfl))⟩,
  ⟨28412, .support (SupportBatch91.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok14 (by rfl) (by rfl))⟩,
  ⟨28414, .support (SupportBatch91.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok14 (by rfl) (by rfl))⟩,
  ⟨28415, .support (SupportBatch91.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok14 (by rfl) (by rfl))⟩,
  ⟨28420, .support (SupportBatch91.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok15 (by rfl) (by rfl))⟩,
  ⟨28421, .support (SupportBatch91.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok15 (by rfl) (by rfl))⟩,
  ⟨28444, .support (SupportBatch91.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok16 (by rfl) (by rfl))⟩,
  ⟨28466, .support (SupportBatch91.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok18 (by rfl) (by rfl))⟩,
  ⟨28467, .support (SupportBatch91.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok18 (by rfl) (by rfl))⟩,
  ⟨28479, .support (SupportBatch91.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok19 (by rfl) (by rfl))⟩,
  ⟨28486, .support (SupportBatch91.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok19 (by rfl) (by rfl))⟩,
  ⟨28490, .support (SupportBatch91.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok19 (by rfl) (by rfl))⟩,
  ⟨28537, .support (SupportBatch91.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok21 (by rfl) (by rfl))⟩,
  ⟨28538, .support (SupportBatch91.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok21 (by rfl) (by rfl))⟩,
  ⟨28539, .support (SupportBatch91.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok21 (by rfl) (by rfl))⟩,
  ⟨28541, .support (SupportBatch91.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok21 (by rfl) (by rfl))⟩,
  ⟨28546, .support (SupportBatch91.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok23 (by rfl) (by rfl))⟩,
  ⟨28547, .support (SupportBatch91.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok23 (by rfl) (by rfl))⟩,
  ⟨28548, .support (SupportBatch91.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok23 (by rfl) (by rfl))⟩,
  ⟨28551, .support (SupportBatch91.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch91.ok23 (by rfl) (by rfl))⟩,
  ⟨28560, .support (SupportBatch91.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch91.ok24 (by rfl) (by rfl))⟩,
  ⟨28562, .support (SupportBatch91.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch91.ok24 (by rfl) (by rfl))⟩,
  ⟨28563, .support (SupportBatch91.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch91.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block460.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block460.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes460
