module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block183
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes183
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨27671, .support (SupportBatch52.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok11 (by rfl) (by rfl))⟩,
  ⟨27676, .support (SupportBatch52.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok11 (by rfl) (by rfl))⟩,
  ⟨27711, .support (SupportBatch52.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok11 (by rfl) (by rfl))⟩,
  ⟨27724, .support (SupportBatch52.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok12 (by rfl) (by rfl))⟩,
  ⟨27729, .support (SupportBatch52.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok12 (by rfl) (by rfl))⟩,
  ⟨27730, .support (SupportBatch52.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok12 (by rfl) (by rfl))⟩,
  ⟨27762, .support (SupportBatch52.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok12 (by rfl) (by rfl))⟩,
  ⟨27927, .support (SupportBatch52.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok13 (by rfl) (by rfl))⟩,
  ⟨27932, .support (SupportBatch52.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok13 (by rfl) (by rfl))⟩,
  ⟨27952, .support (SupportBatch52.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok13 (by rfl) (by rfl))⟩,
  ⟨28025, .support (SupportBatch52.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok13 (by rfl) (by rfl))⟩,
  ⟨28061, .support (SupportBatch52.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok14 (by rfl) (by rfl))⟩,
  ⟨28063, .support (SupportBatch52.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok14 (by rfl) (by rfl))⟩,
  ⟨28067, .support (SupportBatch52.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok14 (by rfl) (by rfl))⟩,
  ⟨28070, .support (SupportBatch52.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok15 (by rfl) (by rfl))⟩,
  ⟨28072, .support (SupportBatch52.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok15 (by rfl) (by rfl))⟩,
  ⟨28076, .support (SupportBatch52.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok15 (by rfl) (by rfl))⟩,
  ⟨28204, .support (SupportBatch52.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok16 (by rfl) (by rfl))⟩,
  ⟨28339, .support (SupportBatch52.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok16 (by rfl) (by rfl))⟩,
  ⟨28341, .support (SupportBatch52.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok16 (by rfl) (by rfl))⟩,
  ⟨28346, .support (SupportBatch52.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok17 (by rfl) (by rfl))⟩,
  ⟨28348, .support (SupportBatch52.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok17 (by rfl) (by rfl))⟩,
  ⟨28400, .support (SupportBatch52.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok17 (by rfl) (by rfl))⟩,
  ⟨28591, .support (SupportBatch52.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok17 (by rfl) (by rfl))⟩,
  ⟨28592, .support (SupportBatch52.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok18 (by rfl) (by rfl))⟩,
  ⟨28594, .support (SupportBatch52.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok18 (by rfl) (by rfl))⟩,
  ⟨28595, .support (SupportBatch52.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok18 (by rfl) (by rfl))⟩,
  ⟨28596, .support (SupportBatch52.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok18 (by rfl) (by rfl))⟩,
  ⟨28604, .support (SupportBatch52.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok19 (by rfl) (by rfl))⟩,
  ⟨28638, .support (SupportBatch52.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok20 (by rfl) (by rfl))⟩,
  ⟨28642, .support (SupportBatch52.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok20 (by rfl) (by rfl))⟩,
  ⟨28667, .support (SupportBatch52.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok20 (by rfl) (by rfl))⟩,
  ⟨28672, .support (SupportBatch52.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok20 (by rfl) (by rfl))⟩,
  ⟨28679, .support (SupportBatch52.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok21 (by rfl) (by rfl))⟩,
  ⟨28683, .support (SupportBatch52.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok21 (by rfl) (by rfl))⟩,
  ⟨28686, .support (SupportBatch52.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok21 (by rfl) (by rfl))⟩,
  ⟨28720, .support (SupportBatch52.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok22 (by rfl) (by rfl))⟩,
  ⟨28726, .support (SupportBatch52.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok22 (by rfl) (by rfl))⟩,
  ⟨28729, .support (SupportBatch52.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok22 (by rfl) (by rfl))⟩,
  ⟨28731, .support (SupportBatch52.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block183.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block183.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes183
