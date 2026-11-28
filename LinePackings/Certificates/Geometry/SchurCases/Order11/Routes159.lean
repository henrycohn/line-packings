module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block159
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch47

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes159
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨23391, .support (SupportBatch47.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok9 (by rfl) (by rfl))⟩,
  ⟨23399, .support (SupportBatch47.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok10 (by rfl) (by rfl))⟩,
  ⟨23406, .support (SupportBatch47.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok10 (by rfl) (by rfl))⟩,
  ⟨23408, .support (SupportBatch47.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok10 (by rfl) (by rfl))⟩,
  ⟨23409, .support (SupportBatch47.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok10 (by rfl) (by rfl))⟩,
  ⟨23413, .support (SupportBatch47.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok11 (by rfl) (by rfl))⟩,
  ⟨23415, .support (SupportBatch47.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok11 (by rfl) (by rfl))⟩,
  ⟨23419, .support (SupportBatch47.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok11 (by rfl) (by rfl))⟩,
  ⟨23425, .support (SupportBatch47.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok11 (by rfl) (by rfl))⟩,
  ⟨23427, .support (SupportBatch47.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok12 (by rfl) (by rfl))⟩,
  ⟨23431, .support (SupportBatch47.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok12 (by rfl) (by rfl))⟩,
  ⟨23442, .support (SupportBatch47.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok12 (by rfl) (by rfl))⟩,
  ⟨23444, .support (SupportBatch47.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok12 (by rfl) (by rfl))⟩,
  ⟨23445, .support (SupportBatch47.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok13 (by rfl) (by rfl))⟩,
  ⟨23447, .support (SupportBatch47.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok13 (by rfl) (by rfl))⟩,
  ⟨23448, .support (SupportBatch47.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok13 (by rfl) (by rfl))⟩,
  ⟨23449, .support (SupportBatch47.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok13 (by rfl) (by rfl))⟩,
  ⟨23450, .support (SupportBatch47.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok14 (by rfl) (by rfl))⟩,
  ⟨23455, .support (SupportBatch47.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok14 (by rfl) (by rfl))⟩,
  ⟨23456, .support (SupportBatch47.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok14 (by rfl) (by rfl))⟩,
  ⟨23457, .support (SupportBatch47.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok14 (by rfl) (by rfl))⟩,
  ⟨23459, .support (SupportBatch47.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok15 (by rfl) (by rfl))⟩,
  ⟨23460, .support (SupportBatch47.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok15 (by rfl) (by rfl))⟩,
  ⟨23463, .support (SupportBatch47.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok15 (by rfl) (by rfl))⟩,
  ⟨23466, .support (SupportBatch47.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok15 (by rfl) (by rfl))⟩,
  ⟨23475, .support (SupportBatch47.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok16 (by rfl) (by rfl))⟩,
  ⟨23484, .support (SupportBatch47.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok16 (by rfl) (by rfl))⟩,
  ⟨23486, .support (SupportBatch47.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok17 (by rfl) (by rfl))⟩,
  ⟨23488, .support (SupportBatch47.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok17 (by rfl) (by rfl))⟩,
  ⟨23490, .support (SupportBatch47.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok17 (by rfl) (by rfl))⟩,
  ⟨23492, .support (SupportBatch47.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok17 (by rfl) (by rfl))⟩,
  ⟨23495, .support (SupportBatch47.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok18 (by rfl) (by rfl))⟩,
  ⟨23499, .support (SupportBatch47.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch47.ok18 (by rfl) (by rfl))⟩,
  ⟨23501, .support (SupportBatch47.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch47.ok18 (by rfl) (by rfl))⟩,
  ⟨23503, .support (SupportBatch47.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch47.ok18 (by rfl) (by rfl))⟩,
  ⟨23524, .support (SupportBatch47.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch47.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block159.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block159.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes159
