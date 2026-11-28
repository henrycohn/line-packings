module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block107
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes107
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15956, .support (SupportBatch34.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok10 (by rfl) (by rfl))⟩,
  ⟨15957, .support (SupportBatch34.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok11 (by rfl) (by rfl))⟩,
  ⟨15959, .support (SupportBatch34.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok11 (by rfl) (by rfl))⟩,
  ⟨15960, .support (SupportBatch34.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok11 (by rfl) (by rfl))⟩,
  ⟨15961, .support (SupportBatch34.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok11 (by rfl) (by rfl))⟩,
  ⟨15962, .support (SupportBatch34.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok12 (by rfl) (by rfl))⟩,
  ⟨15963, .support (SupportBatch34.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok12 (by rfl) (by rfl))⟩,
  ⟨15964, .support (SupportBatch34.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok12 (by rfl) (by rfl))⟩,
  ⟨15966, .support (SupportBatch34.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok13 (by rfl) (by rfl))⟩,
  ⟨15967, .support (SupportBatch34.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok13 (by rfl) (by rfl))⟩,
  ⟨15968, .support (SupportBatch34.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok13 (by rfl) (by rfl))⟩,
  ⟨15969, .support (SupportBatch34.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok13 (by rfl) (by rfl))⟩,
  ⟨15970, .support (SupportBatch34.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok14 (by rfl) (by rfl))⟩,
  ⟨15972, .support (SupportBatch34.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok14 (by rfl) (by rfl))⟩,
  ⟨15973, .support (SupportBatch34.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok14 (by rfl) (by rfl))⟩,
  ⟨15974, .support (SupportBatch34.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok15 (by rfl) (by rfl))⟩,
  ⟨15975, .support (SupportBatch34.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok15 (by rfl) (by rfl))⟩,
  ⟨15978, .support (SupportBatch34.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok15 (by rfl) (by rfl))⟩,
  ⟨15980, .support (SupportBatch34.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok16 (by rfl) (by rfl))⟩,
  ⟨15981, .support (SupportBatch34.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok16 (by rfl) (by rfl))⟩,
  ⟨15985, .support (SupportBatch34.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok16 (by rfl) (by rfl))⟩,
  ⟨15986, .support (SupportBatch34.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok16 (by rfl) (by rfl))⟩,
  ⟨15987, .support (SupportBatch34.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok17 (by rfl) (by rfl))⟩,
  ⟨15988, .support (SupportBatch34.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok17 (by rfl) (by rfl))⟩,
  ⟨15989, .support (SupportBatch34.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok17 (by rfl) (by rfl))⟩,
  ⟨15991, .support (SupportBatch34.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok17 (by rfl) (by rfl))⟩,
  ⟨15992, .support (SupportBatch34.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok18 (by rfl) (by rfl))⟩,
  ⟨15994, .support (SupportBatch34.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok18 (by rfl) (by rfl))⟩,
  ⟨15995, .support (SupportBatch34.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok18 (by rfl) (by rfl))⟩,
  ⟨15997, .support (SupportBatch34.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok19 (by rfl) (by rfl))⟩,
  ⟨15998, .support (SupportBatch34.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok19 (by rfl) (by rfl))⟩,
  ⟨16000, .support (SupportBatch34.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok19 (by rfl) (by rfl))⟩,
  ⟨16001, .support (SupportBatch34.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok20 (by rfl) (by rfl))⟩,
  ⟨16003, .support (SupportBatch34.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok20 (by rfl) (by rfl))⟩,
  ⟨16004, .support (SupportBatch34.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok20 (by rfl) (by rfl))⟩,
  ⟨16006, .support (SupportBatch34.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok20 (by rfl) (by rfl))⟩,
  ⟨16007, .support (SupportBatch34.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok21 (by rfl) (by rfl))⟩,
  ⟨16008, .support (SupportBatch34.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok21 (by rfl) (by rfl))⟩,
  ⟨16010, .support (SupportBatch34.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok21 (by rfl) (by rfl))⟩,
  ⟨16012, .support (SupportBatch34.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok21 (by rfl) (by rfl))⟩,
  ⟨16016, .support (SupportBatch34.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok22 (by rfl) (by rfl))⟩,
  ⟨16018, .support (SupportBatch34.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok22 (by rfl) (by rfl))⟩,
  ⟨16019, .support (SupportBatch34.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block107.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block107.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes107
