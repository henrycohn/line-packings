module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block141
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes141
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨19446, .support (SupportBatch43.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok7 (by rfl) (by rfl))⟩,
  ⟨19448, .support (SupportBatch43.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok7 (by rfl) (by rfl))⟩,
  ⟨19455, .support (SupportBatch43.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok7 (by rfl) (by rfl))⟩,
  ⟨19465, .support (SupportBatch43.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok8 (by rfl) (by rfl))⟩,
  ⟨19466, .support (SupportBatch43.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok8 (by rfl) (by rfl))⟩,
  ⟨19467, .support (SupportBatch43.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok8 (by rfl) (by rfl))⟩,
  ⟨19469, .support (SupportBatch43.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok8 (by rfl) (by rfl))⟩,
  ⟨19470, .support (SupportBatch43.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok9 (by rfl) (by rfl))⟩,
  ⟨19479, .support (SupportBatch43.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok9 (by rfl) (by rfl))⟩,
  ⟨19482, .support (SupportBatch43.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok9 (by rfl) (by rfl))⟩,
  ⟨19488, .support (SupportBatch43.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok10 (by rfl) (by rfl))⟩,
  ⟨19498, .support (SupportBatch43.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok10 (by rfl) (by rfl))⟩,
  ⟨19501, .support (SupportBatch43.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok10 (by rfl) (by rfl))⟩,
  ⟨19506, .support (SupportBatch43.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok10 (by rfl) (by rfl))⟩,
  ⟨19507, .support (SupportBatch43.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok11 (by rfl) (by rfl))⟩,
  ⟨19509, .support (SupportBatch43.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok11 (by rfl) (by rfl))⟩,
  ⟨19510, .support (SupportBatch43.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok11 (by rfl) (by rfl))⟩,
  ⟨19511, .support (SupportBatch43.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok11 (by rfl) (by rfl))⟩,
  ⟨19514, .support (SupportBatch43.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok12 (by rfl) (by rfl))⟩,
  ⟨19517, .support (SupportBatch43.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok12 (by rfl) (by rfl))⟩,
  ⟨19522, .support (SupportBatch43.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok12 (by rfl) (by rfl))⟩,
  ⟨19524, .support (SupportBatch43.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok12 (by rfl) (by rfl))⟩,
  ⟨19526, .support (SupportBatch43.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok13 (by rfl) (by rfl))⟩,
  ⟨19528, .support (SupportBatch43.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok13 (by rfl) (by rfl))⟩,
  ⟨19529, .support (SupportBatch43.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok13 (by rfl) (by rfl))⟩,
  ⟨19532, .support (SupportBatch43.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok13 (by rfl) (by rfl))⟩,
  ⟨19535, .support (SupportBatch43.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok14 (by rfl) (by rfl))⟩,
  ⟨19537, .support (SupportBatch43.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok14 (by rfl) (by rfl))⟩,
  ⟨19541, .support (SupportBatch43.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok14 (by rfl) (by rfl))⟩,
  ⟨19554, .support (SupportBatch43.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok14 (by rfl) (by rfl))⟩,
  ⟨19558, .support (SupportBatch43.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok15 (by rfl) (by rfl))⟩,
  ⟨19560, .support (SupportBatch43.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok15 (by rfl) (by rfl))⟩,
  ⟨19563, .support (SupportBatch43.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok15 (by rfl) (by rfl))⟩,
  ⟨19565, .support (SupportBatch43.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok15 (by rfl) (by rfl))⟩,
  ⟨19567, .support (SupportBatch43.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok16 (by rfl) (by rfl))⟩,
  ⟨19568, .support (SupportBatch43.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok16 (by rfl) (by rfl))⟩,
  ⟨19569, .support (SupportBatch43.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok16 (by rfl) (by rfl))⟩,
  ⟨19570, .support (SupportBatch43.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok16 (by rfl) (by rfl))⟩,
  ⟨19574, .support (SupportBatch43.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok17 (by rfl) (by rfl))⟩,
  ⟨19576, .support (SupportBatch43.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok17 (by rfl) (by rfl))⟩,
  ⟨19578, .support (SupportBatch43.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok17 (by rfl) (by rfl))⟩,
  ⟨19579, .support (SupportBatch43.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok18 (by rfl) (by rfl))⟩,
  ⟨19582, .support (SupportBatch43.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok18 (by rfl) (by rfl))⟩,
  ⟨19584, .support (SupportBatch43.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block141.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block141.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes141
