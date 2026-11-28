module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block27
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch10
public import LinePackings.Certificates.Cases.Order11.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes27
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4446, .support (SupportBatch9.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok48 (by rfl) (by rfl))⟩,
  ⟨4447, .support (SupportBatch9.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok48 (by rfl) (by rfl))⟩,
  ⟨4448, .support (SupportBatch9.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok48 (by rfl) (by rfl))⟩,
  ⟨4449, .support (SupportBatch9.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok48 (by rfl) (by rfl))⟩,
  ⟨4450, .support (SupportBatch9.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨4452, .support (SupportBatch9.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨4453, .support (SupportBatch9.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨4454, .support (SupportBatch9.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨4455, .support (SupportBatch10.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨4456, .support (SupportBatch10.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨4457, .support (SupportBatch10.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨4458, .support (SupportBatch10.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨4459, .support (SupportBatch10.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨4460, .support (SupportBatch10.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨4461, .support (SupportBatch10.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨4462, .support (SupportBatch10.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨4463, .support (SupportBatch10.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨4464, .support (SupportBatch10.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨4465, .support (SupportBatch10.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨4467, .support (SupportBatch10.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨4468, .support (SupportBatch10.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨4469, .support (SupportBatch10.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨4470, .support (SupportBatch10.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨4471, .support (SupportBatch10.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨4472, .support (SupportBatch10.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨4473, .support (SupportBatch10.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨4474, .support (SupportBatch10.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨4475, .support (SupportBatch10.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨4476, .support (SupportBatch10.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨4477, .support (SupportBatch10.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨4478, .support (SupportBatch10.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨4479, .support (SupportBatch10.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨4480, .support (SupportBatch10.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨4481, .support (SupportBatch10.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨4482, .support (SupportBatch10.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨4483, .support (SupportBatch10.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨4486, .support (SupportBatch10.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨4487, .support (SupportBatch10.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨4489, .support (SupportBatch10.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨4490, .support (SupportBatch10.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨4491, .support (SupportBatch10.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨4492, .support (SupportBatch10.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨4493, .support (SupportBatch10.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨4494, .support (SupportBatch10.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨4495, .support (SupportBatch10.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨4496, .support (SupportBatch10.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨4498, .support (SupportBatch10.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨4499, .support (SupportBatch10.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨4500, .support (SupportBatch10.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨4501, .support (SupportBatch10.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨4502, .support (SupportBatch10.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨4503, .support (SupportBatch10.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨4504, .support (SupportBatch10.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨4505, .support (SupportBatch10.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨4506, .support (SupportBatch10.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨4507, .support (SupportBatch10.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block27.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block27.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes27
