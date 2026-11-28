module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block179
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch51

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes179
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨25642, .support (SupportBatch51.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok7 (by rfl) (by rfl))⟩,
  ⟨25644, .support (SupportBatch51.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok7 (by rfl) (by rfl))⟩,
  ⟨25674, .support (SupportBatch51.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok8 (by rfl) (by rfl))⟩,
  ⟨25681, .support (SupportBatch51.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok8 (by rfl) (by rfl))⟩,
  ⟨25684, .support (SupportBatch51.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok8 (by rfl) (by rfl))⟩,
  ⟨25691, .support (SupportBatch51.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok8 (by rfl) (by rfl))⟩,
  ⟨25706, .support (SupportBatch51.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok9 (by rfl) (by rfl))⟩,
  ⟨25721, .support (SupportBatch51.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok9 (by rfl) (by rfl))⟩,
  ⟨25758, .support (SupportBatch51.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok9 (by rfl) (by rfl))⟩,
  ⟨25783, .support (SupportBatch51.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok9 (by rfl) (by rfl))⟩,
  ⟨25786, .support (SupportBatch51.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok10 (by rfl) (by rfl))⟩,
  ⟨25788, .support (SupportBatch51.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok10 (by rfl) (by rfl))⟩,
  ⟨25790, .support (SupportBatch51.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok10 (by rfl) (by rfl))⟩,
  ⟨25793, .support (SupportBatch51.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok10 (by rfl) (by rfl))⟩,
  ⟨25867, .support (SupportBatch51.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok11 (by rfl) (by rfl))⟩,
  ⟨25883, .support (SupportBatch51.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok11 (by rfl) (by rfl))⟩,
  ⟨25889, .support (SupportBatch51.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok12 (by rfl) (by rfl))⟩,
  ⟨25900, .support (SupportBatch51.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok12 (by rfl) (by rfl))⟩,
  ⟨25911, .support (SupportBatch51.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok12 (by rfl) (by rfl))⟩,
  ⟨25950, .support (SupportBatch51.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok13 (by rfl) (by rfl))⟩,
  ⟨25961, .support (SupportBatch51.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok14 (by rfl) (by rfl))⟩,
  ⟨25969, .support (SupportBatch51.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok14 (by rfl) (by rfl))⟩,
  ⟨25970, .support (SupportBatch51.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok14 (by rfl) (by rfl))⟩,
  ⟨25973, .support (SupportBatch51.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok14 (by rfl) (by rfl))⟩,
  ⟨25974, .support (SupportBatch51.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok15 (by rfl) (by rfl))⟩,
  ⟨25983, .support (SupportBatch51.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok15 (by rfl) (by rfl))⟩,
  ⟨25986, .support (SupportBatch51.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok15 (by rfl) (by rfl))⟩,
  ⟨26027, .support (SupportBatch51.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok15 (by rfl) (by rfl))⟩,
  ⟨26030, .support (SupportBatch51.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok16 (by rfl) (by rfl))⟩,
  ⟨26036, .support (SupportBatch51.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok16 (by rfl) (by rfl))⟩,
  ⟨26042, .support (SupportBatch51.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok16 (by rfl) (by rfl))⟩,
  ⟨26043, .support (SupportBatch51.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok17 (by rfl) (by rfl))⟩,
  ⟨26052, .support (SupportBatch51.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok17 (by rfl) (by rfl))⟩,
  ⟨26058, .support (SupportBatch51.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok17 (by rfl) (by rfl))⟩,
  ⟨26060, .support (SupportBatch51.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok17 (by rfl) (by rfl))⟩,
  ⟨26078, .support (SupportBatch51.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok18 (by rfl) (by rfl))⟩,
  ⟨26086, .support (SupportBatch51.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok18 (by rfl) (by rfl))⟩,
  ⟨26098, .support (SupportBatch51.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok18 (by rfl) (by rfl))⟩,
  ⟨26100, .support (SupportBatch51.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok18 (by rfl) (by rfl))⟩,
  ⟨26110, .support (SupportBatch51.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok19 (by rfl) (by rfl))⟩,
  ⟨26115, .support (SupportBatch51.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok19 (by rfl) (by rfl))⟩,
  ⟨26119, .support (SupportBatch51.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok19 (by rfl) (by rfl))⟩,
  ⟨26127, .support (SupportBatch51.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok19 (by rfl) (by rfl))⟩,
  ⟨26134, .support (SupportBatch51.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok20 (by rfl) (by rfl))⟩,
  ⟨26148, .support (SupportBatch51.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok21 (by rfl) (by rfl))⟩,
  ⟨26149, .support (SupportBatch51.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok21 (by rfl) (by rfl))⟩,
  ⟨26151, .support (SupportBatch51.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok21 (by rfl) (by rfl))⟩,
  ⟨26167, .support (SupportBatch51.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok22 (by rfl) (by rfl))⟩,
  ⟨26168, .support (SupportBatch51.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok22 (by rfl) (by rfl))⟩,
  ⟨26169, .support (SupportBatch51.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok22 (by rfl) (by rfl))⟩,
  ⟨26170, .support (SupportBatch51.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok23 (by rfl) (by rfl))⟩,
  ⟨26171, .support (SupportBatch51.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block179.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block179.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes179
