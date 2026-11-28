module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block149
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch45

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes149
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨21450, .support (SupportBatch45.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok5 (by rfl) (by rfl))⟩,
  ⟨21452, .support (SupportBatch45.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok5 (by rfl) (by rfl))⟩,
  ⟨21455, .support (SupportBatch45.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok5 (by rfl) (by rfl))⟩,
  ⟨21467, .support (SupportBatch45.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok5 (by rfl) (by rfl))⟩,
  ⟨21482, .support (SupportBatch45.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok6 (by rfl) (by rfl))⟩,
  ⟨21488, .support (SupportBatch45.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok6 (by rfl) (by rfl))⟩,
  ⟨21511, .support (SupportBatch45.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok6 (by rfl) (by rfl))⟩,
  ⟨21512, .support (SupportBatch45.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok6 (by rfl) (by rfl))⟩,
  ⟨21513, .support (SupportBatch45.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok7 (by rfl) (by rfl))⟩,
  ⟨21527, .support (SupportBatch45.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok7 (by rfl) (by rfl))⟩,
  ⟨21530, .support (SupportBatch45.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok7 (by rfl) (by rfl))⟩,
  ⟨21569, .support (SupportBatch45.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok7 (by rfl) (by rfl))⟩,
  ⟨21572, .support (SupportBatch45.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok8 (by rfl) (by rfl))⟩,
  ⟨21574, .support (SupportBatch45.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok8 (by rfl) (by rfl))⟩,
  ⟨21576, .support (SupportBatch45.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok8 (by rfl) (by rfl))⟩,
  ⟨21577, .support (SupportBatch45.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok8 (by rfl) (by rfl))⟩,
  ⟨21578, .support (SupportBatch45.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok9 (by rfl) (by rfl))⟩,
  ⟨21585, .support (SupportBatch45.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok9 (by rfl) (by rfl))⟩,
  ⟨21601, .support (SupportBatch45.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok9 (by rfl) (by rfl))⟩,
  ⟨21608, .support (SupportBatch45.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok10 (by rfl) (by rfl))⟩,
  ⟨21610, .support (SupportBatch45.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok10 (by rfl) (by rfl))⟩,
  ⟨21612, .support (SupportBatch45.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok10 (by rfl) (by rfl))⟩,
  ⟨21617, .support (SupportBatch45.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok11 (by rfl) (by rfl))⟩,
  ⟨21635, .support (SupportBatch45.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok11 (by rfl) (by rfl))⟩,
  ⟨21643, .support (SupportBatch45.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok11 (by rfl) (by rfl))⟩,
  ⟨21644, .support (SupportBatch45.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok11 (by rfl) (by rfl))⟩,
  ⟨21645, .support (SupportBatch45.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok12 (by rfl) (by rfl))⟩,
  ⟨21646, .support (SupportBatch45.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok12 (by rfl) (by rfl))⟩,
  ⟨21647, .support (SupportBatch45.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok12 (by rfl) (by rfl))⟩,
  ⟨21648, .support (SupportBatch45.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok12 (by rfl) (by rfl))⟩,
  ⟨21649, .support (SupportBatch45.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok13 (by rfl) (by rfl))⟩,
  ⟨21650, .support (SupportBatch45.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok13 (by rfl) (by rfl))⟩,
  ⟨21651, .support (SupportBatch45.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok13 (by rfl) (by rfl))⟩,
  ⟨21653, .support (SupportBatch45.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok13 (by rfl) (by rfl))⟩,
  ⟨21654, .support (SupportBatch45.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok14 (by rfl) (by rfl))⟩,
  ⟨21656, .support (SupportBatch45.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok14 (by rfl) (by rfl))⟩,
  ⟨21684, .support (SupportBatch45.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok14 (by rfl) (by rfl))⟩,
  ⟨21685, .support (SupportBatch45.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok14 (by rfl) (by rfl))⟩,
  ⟨21686, .support (SupportBatch45.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok15 (by rfl) (by rfl))⟩,
  ⟨21687, .support (SupportBatch45.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok15 (by rfl) (by rfl))⟩,
  ⟨21690, .support (SupportBatch45.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch45.ok15 (by rfl) (by rfl))⟩,
  ⟨21696, .support (SupportBatch45.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch45.ok15 (by rfl) (by rfl))⟩,
  ⟨21701, .support (SupportBatch45.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch45.ok16 (by rfl) (by rfl))⟩,
  ⟨21703, .support (SupportBatch45.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch45.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block149.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block149.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes149
