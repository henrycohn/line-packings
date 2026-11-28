module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block24
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes24
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4244, .support (SupportBatch9.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨4245, .support (SupportBatch9.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨4246, .support (SupportBatch9.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨4247, .support (SupportBatch9.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨4248, .support (SupportBatch9.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨4249, .support (SupportBatch9.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok3 (by rfl) (by rfl))⟩,
  ⟨4250, .support (SupportBatch9.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨4251, .support (SupportBatch9.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨4252, .support (SupportBatch9.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨4253, .support (SupportBatch9.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok4 (by rfl) (by rfl))⟩,
  ⟨4254, .support (SupportBatch9.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨4255, .support (SupportBatch9.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨4256, .support (SupportBatch9.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨4257, .support (SupportBatch9.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok5 (by rfl) (by rfl))⟩,
  ⟨4258, .support (SupportBatch9.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨4259, .support (SupportBatch9.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨4260, .support (SupportBatch9.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨4261, .support (SupportBatch9.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok6 (by rfl) (by rfl))⟩,
  ⟨4262, .support (SupportBatch9.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨4263, .support (SupportBatch9.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨4264, .support (SupportBatch9.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨4265, .support (SupportBatch9.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok7 (by rfl) (by rfl))⟩,
  ⟨4266, .support (SupportBatch9.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨4267, .support (SupportBatch9.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨4268, .support (SupportBatch9.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨4269, .support (SupportBatch9.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok8 (by rfl) (by rfl))⟩,
  ⟨4271, .support (SupportBatch9.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨4275, .support (SupportBatch9.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨4276, .support (SupportBatch9.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨4278, .support (SupportBatch9.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok9 (by rfl) (by rfl))⟩,
  ⟨4279, .support (SupportBatch9.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨4280, .support (SupportBatch9.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨4281, .support (SupportBatch9.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨4282, .support (SupportBatch9.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok10 (by rfl) (by rfl))⟩,
  ⟨4283, .support (SupportBatch9.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨4284, .support (SupportBatch9.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨4285, .support (SupportBatch9.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨4286, .support (SupportBatch9.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok11 (by rfl) (by rfl))⟩,
  ⟨4287, .support (SupportBatch9.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨4288, .support (SupportBatch9.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨4289, .support (SupportBatch9.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨4290, .support (SupportBatch9.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok12 (by rfl) (by rfl))⟩,
  ⟨4291, .support (SupportBatch9.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨4292, .support (SupportBatch9.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨4293, .support (SupportBatch9.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨4294, .support (SupportBatch9.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok13 (by rfl) (by rfl))⟩,
  ⟨4295, .support (SupportBatch9.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨4296, .support (SupportBatch9.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨4297, .support (SupportBatch9.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨4298, .support (SupportBatch9.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok14 (by rfl) (by rfl))⟩,
  ⟨4299, .support (SupportBatch9.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨4300, .support (SupportBatch9.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨4301, .support (SupportBatch9.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨4304, .support (SupportBatch9.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok15 (by rfl) (by rfl))⟩,
  ⟨4305, .support (SupportBatch9.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨4306, .support (SupportBatch9.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨4307, .support (SupportBatch9.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨4308, .support (SupportBatch9.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨4309, .support (SupportBatch9.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block24.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block24.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes24
