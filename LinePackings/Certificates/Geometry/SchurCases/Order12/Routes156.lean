module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block156
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes156
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9772, .support (SupportBatch35.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok10 (by rfl) (by rfl))⟩,
  ⟨9775, .support (SupportBatch35.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok10 (by rfl) (by rfl))⟩,
  ⟨9776, .support (SupportBatch35.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok10 (by rfl) (by rfl))⟩,
  ⟨9778, .support (SupportBatch35.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok11 (by rfl) (by rfl))⟩,
  ⟨9779, .support (SupportBatch35.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok11 (by rfl) (by rfl))⟩,
  ⟨9784, .support (SupportBatch35.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok11 (by rfl) (by rfl))⟩,
  ⟨9786, .support (SupportBatch35.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok11 (by rfl) (by rfl))⟩,
  ⟨9787, .support (SupportBatch35.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok12 (by rfl) (by rfl))⟩,
  ⟨9788, .support (SupportBatch35.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok12 (by rfl) (by rfl))⟩,
  ⟨9792, .support (SupportBatch35.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok13 (by rfl) (by rfl))⟩,
  ⟨9794, .support (SupportBatch35.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok13 (by rfl) (by rfl))⟩,
  ⟨9798, .support (SupportBatch35.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok13 (by rfl) (by rfl))⟩,
  ⟨9800, .support (SupportBatch35.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok13 (by rfl) (by rfl))⟩,
  ⟨9810, .support (SupportBatch35.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok14 (by rfl) (by rfl))⟩,
  ⟨9811, .positive (stress1Chunk_sound StressBatch2.ok6 9811 (by decide))⟩,
  ⟨9812, .support (SupportBatch35.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok14 (by rfl) (by rfl))⟩,
  ⟨9813, .support (SupportBatch35.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok14 (by rfl) (by rfl))⟩,
  ⟨9814, .support (SupportBatch35.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok14 (by rfl) (by rfl))⟩,
  ⟨9815, .support (SupportBatch35.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok15 (by rfl) (by rfl))⟩,
  ⟨9816, .support (SupportBatch35.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok15 (by rfl) (by rfl))⟩,
  ⟨9817, .support (SupportBatch35.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok15 (by rfl) (by rfl))⟩,
  ⟨9818, .support (SupportBatch35.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok15 (by rfl) (by rfl))⟩,
  ⟨9819, .support (SupportBatch35.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok16 (by rfl) (by rfl))⟩,
  ⟨9820, .support (SupportBatch35.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok16 (by rfl) (by rfl))⟩,
  ⟨9821, .support (SupportBatch35.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok16 (by rfl) (by rfl))⟩,
  ⟨9822, .support (SupportBatch35.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok16 (by rfl) (by rfl))⟩,
  ⟨9823, .support (SupportBatch35.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok17 (by rfl) (by rfl))⟩,
  ⟨9824, .support (SupportBatch35.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok17 (by rfl) (by rfl))⟩,
  ⟨9825, .support (SupportBatch35.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok17 (by rfl) (by rfl))⟩,
  ⟨9827, .support (SupportBatch35.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok17 (by rfl) (by rfl))⟩,
  ⟨9828, .support (SupportBatch35.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok18 (by rfl) (by rfl))⟩,
  ⟨9829, .support (SupportBatch35.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok18 (by rfl) (by rfl))⟩,
  ⟨9830, .support (SupportBatch35.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok18 (by rfl) (by rfl))⟩,
  ⟨9831, .support (SupportBatch35.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok18 (by rfl) (by rfl))⟩,
  ⟨9832, .support (SupportBatch35.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok19 (by rfl) (by rfl))⟩,
  ⟨9833, .support (SupportBatch35.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok19 (by rfl) (by rfl))⟩,
  ⟨9834, .support (SupportBatch35.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok19 (by rfl) (by rfl))⟩,
  ⟨9835, .support (SupportBatch35.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok19 (by rfl) (by rfl))⟩,
  ⟨9836, .support (SupportBatch35.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block156.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block156.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes156
