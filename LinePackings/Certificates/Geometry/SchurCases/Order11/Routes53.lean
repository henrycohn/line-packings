module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block53
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch18

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes53
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨9747, .support (SupportBatch18.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok14 (by rfl) (by rfl))⟩,
  ⟨9748, .support (SupportBatch18.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok15 (by rfl) (by rfl))⟩,
  ⟨9760, .support (SupportBatch18.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok15 (by rfl) (by rfl))⟩,
  ⟨9761, .support (SupportBatch18.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok15 (by rfl) (by rfl))⟩,
  ⟨9763, .support (SupportBatch18.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok15 (by rfl) (by rfl))⟩,
  ⟨9764, .support (SupportBatch18.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok16 (by rfl) (by rfl))⟩,
  ⟨9765, .support (SupportBatch18.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok16 (by rfl) (by rfl))⟩,
  ⟨9766, .support (SupportBatch18.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok16 (by rfl) (by rfl))⟩,
  ⟨9767, .support (SupportBatch18.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok16 (by rfl) (by rfl))⟩,
  ⟨9768, .support (SupportBatch18.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok17 (by rfl) (by rfl))⟩,
  ⟨9769, .support (SupportBatch18.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok17 (by rfl) (by rfl))⟩,
  ⟨9770, .support (SupportBatch18.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok17 (by rfl) (by rfl))⟩,
  ⟨9771, .support (SupportBatch18.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok17 (by rfl) (by rfl))⟩,
  ⟨9772, .support (SupportBatch18.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok18 (by rfl) (by rfl))⟩,
  ⟨9773, .support (SupportBatch18.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok18 (by rfl) (by rfl))⟩,
  ⟨9774, .support (SupportBatch18.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok18 (by rfl) (by rfl))⟩,
  ⟨9775, .support (SupportBatch18.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok18 (by rfl) (by rfl))⟩,
  ⟨9777, .support (SupportBatch18.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok19 (by rfl) (by rfl))⟩,
  ⟨9778, .support (SupportBatch18.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok19 (by rfl) (by rfl))⟩,
  ⟨9779, .support (SupportBatch18.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok19 (by rfl) (by rfl))⟩,
  ⟨9780, .support (SupportBatch18.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok19 (by rfl) (by rfl))⟩,
  ⟨9781, .support (SupportBatch18.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok20 (by rfl) (by rfl))⟩,
  ⟨9783, .support (SupportBatch18.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok20 (by rfl) (by rfl))⟩,
  ⟨9785, .support (SupportBatch18.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok20 (by rfl) (by rfl))⟩,
  ⟨9786, .support (SupportBatch18.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok20 (by rfl) (by rfl))⟩,
  ⟨9787, .support (SupportBatch18.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok21 (by rfl) (by rfl))⟩,
  ⟨9788, .positive (stress1Chunk_sound StressBatch1.ok8 9788 (by decide))⟩,
  ⟨9790, .support (SupportBatch18.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok21 (by rfl) (by rfl))⟩,
  ⟨9791, .support (SupportBatch18.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok21 (by rfl) (by rfl))⟩,
  ⟨9792, .positive (stress1Chunk_sound StressBatch1.ok8 9792 (by decide))⟩,
  ⟨9793, .support (SupportBatch18.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok21 (by rfl) (by rfl))⟩,
  ⟨9794, .support (SupportBatch18.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok22 (by rfl) (by rfl))⟩,
  ⟨9795, .support (SupportBatch18.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok22 (by rfl) (by rfl))⟩,
  ⟨9798, .support (SupportBatch18.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok22 (by rfl) (by rfl))⟩,
  ⟨9799, .support (SupportBatch18.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok22 (by rfl) (by rfl))⟩,
  ⟨9800, .support (SupportBatch18.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok23 (by rfl) (by rfl))⟩,
  ⟨9801, .support (SupportBatch18.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok23 (by rfl) (by rfl))⟩,
  ⟨9802, .support (SupportBatch18.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok23 (by rfl) (by rfl))⟩,
  ⟨9803, .support (SupportBatch18.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok23 (by rfl) (by rfl))⟩,
  ⟨9805, .support (SupportBatch18.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok24 (by rfl) (by rfl))⟩,
  ⟨9809, .support (SupportBatch18.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok24 (by rfl) (by rfl))⟩,
  ⟨9810, .support (SupportBatch18.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok24 (by rfl) (by rfl))⟩,
  ⟨9812, .support (SupportBatch18.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok24 (by rfl) (by rfl))⟩,
  ⟨9813, .support (SupportBatch18.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok25 (by rfl) (by rfl))⟩,
  ⟨9814, .support (SupportBatch18.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok25 (by rfl) (by rfl))⟩,
  ⟨9818, .support (SupportBatch18.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok25 (by rfl) (by rfl))⟩,
  ⟨9819, .support (SupportBatch18.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok26 (by rfl) (by rfl))⟩,
  ⟨9821, .support (SupportBatch18.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok26 (by rfl) (by rfl))⟩,
  ⟨9822, .support (SupportBatch18.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok26 (by rfl) (by rfl))⟩,
  ⟨9823, .support (SupportBatch18.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok26 (by rfl) (by rfl))⟩,
  ⟨9824, .support (SupportBatch18.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok27 (by rfl) (by rfl))⟩,
  ⟨9825, .support (SupportBatch18.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok27 (by rfl) (by rfl))⟩,
  ⟨9826, .support (SupportBatch18.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok27 (by rfl) (by rfl))⟩,
  ⟨9827, .support (SupportBatch18.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok27 (by rfl) (by rfl))⟩,
  ⟨9832, .support (SupportBatch18.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block53.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block53.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes53
