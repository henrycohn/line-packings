module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block80
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch26

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes80
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨12701, .support (SupportBatch26.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok13 (by rfl) (by rfl))⟩,
  ⟨12702, .support (SupportBatch26.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok13 (by rfl) (by rfl))⟩,
  ⟨12708, .support (SupportBatch26.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok13 (by rfl) (by rfl))⟩,
  ⟨12709, .support (SupportBatch26.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok13 (by rfl) (by rfl))⟩,
  ⟨12715, .support (SupportBatch26.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok14 (by rfl) (by rfl))⟩,
  ⟨12725, .support (SupportBatch26.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok14 (by rfl) (by rfl))⟩,
  ⟨12726, .support (SupportBatch26.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok14 (by rfl) (by rfl))⟩,
  ⟨12727, .support (SupportBatch26.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok15 (by rfl) (by rfl))⟩,
  ⟨12738, .support (SupportBatch26.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok15 (by rfl) (by rfl))⟩,
  ⟨12745, .support (SupportBatch26.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok15 (by rfl) (by rfl))⟩,
  ⟨12750, .positive (stress1Chunk_sound StressBatch1.ok14 12750 (by decide))⟩,
  ⟨12752, .support (SupportBatch26.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok15 (by rfl) (by rfl))⟩,
  ⟨12753, .positive (stress1Chunk_sound StressBatch1.ok14 12753 (by decide))⟩,
  ⟨12762, .support (SupportBatch26.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok16 (by rfl) (by rfl))⟩,
  ⟨12781, .support (SupportBatch26.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok16 (by rfl) (by rfl))⟩,
  ⟨12791, .support (SupportBatch26.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok16 (by rfl) (by rfl))⟩,
  ⟨12793, .positive (stress1Chunk_sound StressBatch1.ok14 12793 (by decide))⟩,
  ⟨12794, .support (SupportBatch26.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok16 (by rfl) (by rfl))⟩,
  ⟨12795, .positive (stress1Chunk_sound StressBatch1.ok14 12795 (by decide))⟩,
  ⟨12796, .support (SupportBatch26.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok17 (by rfl) (by rfl))⟩,
  ⟨12797, .support (SupportBatch26.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok17 (by rfl) (by rfl))⟩,
  ⟨12800, .support (SupportBatch26.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok17 (by rfl) (by rfl))⟩,
  ⟨12805, .support (SupportBatch26.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok18 (by rfl) (by rfl))⟩,
  ⟨12806, .support (SupportBatch26.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok18 (by rfl) (by rfl))⟩,
  ⟨12807, .support (SupportBatch26.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok18 (by rfl) (by rfl))⟩,
  ⟨12809, .support (SupportBatch26.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok19 (by rfl) (by rfl))⟩,
  ⟨12811, .support (SupportBatch26.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok19 (by rfl) (by rfl))⟩,
  ⟨12813, .support (SupportBatch26.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok19 (by rfl) (by rfl))⟩,
  ⟨12816, .support (SupportBatch26.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok19 (by rfl) (by rfl))⟩,
  ⟨12829, .support (SupportBatch26.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok20 (by rfl) (by rfl))⟩,
  ⟨12830, .support (SupportBatch26.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok20 (by rfl) (by rfl))⟩,
  ⟨12833, .support (SupportBatch26.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok20 (by rfl) (by rfl))⟩,
  ⟨12840, .positive (stress1Chunk_sound StressBatch1.ok14 12840 (by decide))⟩,
  ⟨12841, .support (SupportBatch26.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok20 (by rfl) (by rfl))⟩,
  ⟨12842, .support (SupportBatch26.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok21 (by rfl) (by rfl))⟩,
  ⟨12843, .support (SupportBatch26.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok21 (by rfl) (by rfl))⟩,
  ⟨12844, .support (SupportBatch26.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok21 (by rfl) (by rfl))⟩,
  ⟨12846, .support (SupportBatch26.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok21 (by rfl) (by rfl))⟩,
  ⟨12852, .support (SupportBatch26.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok22 (by rfl) (by rfl))⟩,
  ⟨12853, .support (SupportBatch26.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok22 (by rfl) (by rfl))⟩,
  ⟨12854, .support (SupportBatch26.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok22 (by rfl) (by rfl))⟩,
  ⟨12857, .support (SupportBatch26.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok23 (by rfl) (by rfl))⟩,
  ⟨12868, .support (SupportBatch26.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok23 (by rfl) (by rfl))⟩,
  ⟨12889, .support (SupportBatch26.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok23 (by rfl) (by rfl))⟩,
  ⟨12890, .support (SupportBatch26.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok23 (by rfl) (by rfl))⟩,
  ⟨12891, .support (SupportBatch26.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok24 (by rfl) (by rfl))⟩,
  ⟨12893, .support (SupportBatch26.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok24 (by rfl) (by rfl))⟩,
  ⟨12935, .positive (stress1Chunk_sound StressBatch1.ok14 12935 (by decide))⟩,
  ⟨12943, .support (SupportBatch26.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok24 (by rfl) (by rfl))⟩,
  ⟨12946, .support (SupportBatch26.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok24 (by rfl) (by rfl))⟩,
  ⟨12947, .support (SupportBatch26.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok25 (by rfl) (by rfl))⟩,
  ⟨12948, .support (SupportBatch26.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok25 (by rfl) (by rfl))⟩,
  ⟨12952, .support (SupportBatch26.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok25 (by rfl) (by rfl))⟩,
  ⟨12954, .support (SupportBatch26.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok26 (by rfl) (by rfl))⟩,
  ⟨12956, .positive (stress1Chunk_sound StressBatch1.ok14 12956 (by decide))⟩,
  ⟨12957, .support (SupportBatch26.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok26 (by rfl) (by rfl))⟩,
  ⟨12958, .positive (stress1Chunk_sound StressBatch1.ok14 12958 (by decide))⟩,
  ⟨12959, .support (SupportBatch26.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok26 (by rfl) (by rfl))⟩,
  ⟨12960, .support (SupportBatch26.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok26 (by rfl) (by rfl))⟩,
  ⟨12962, .support (SupportBatch26.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok27 (by rfl) (by rfl))⟩,
  ⟨12964, .support (SupportBatch26.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok27 (by rfl) (by rfl))⟩,
  ⟨12969, .support (SupportBatch26.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok27 (by rfl) (by rfl))⟩,
  ⟨12970, .support (SupportBatch26.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok28 (by rfl) (by rfl))⟩,
  ⟨12972, .support (SupportBatch26.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok28 (by rfl) (by rfl))⟩,
  ⟨12973, .support (SupportBatch26.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok28 (by rfl) (by rfl))⟩,
  ⟨12974, .support (SupportBatch26.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok28 (by rfl) (by rfl))⟩,
  ⟨12975, .support (SupportBatch26.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok29 (by rfl) (by rfl))⟩,
  ⟨12977, .support (SupportBatch26.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok29 (by rfl) (by rfl))⟩,
  ⟨12978, .support (SupportBatch26.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok29 (by rfl) (by rfl))⟩,
  ⟨12980, .support (SupportBatch26.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok29 (by rfl) (by rfl))⟩,
  ⟨12981, .support (SupportBatch26.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok30 (by rfl) (by rfl))⟩,
  ⟨12983, .support (SupportBatch26.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok30 (by rfl) (by rfl))⟩,
  ⟨12984, .positive (stress1Chunk_sound StressBatch1.ok14 12984 (by decide))⟩,
  ⟨12992, .support (SupportBatch26.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok30 (by rfl) (by rfl))⟩,
  ⟨12993, .support (SupportBatch26.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block80.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block80.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes80
