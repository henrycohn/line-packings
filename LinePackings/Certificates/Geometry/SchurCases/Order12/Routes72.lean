module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block72
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch17

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes72
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5004, .support (SupportBatch17.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok23 (by rfl) (by rfl))⟩,
  ⟨5005, .support (SupportBatch17.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok23 (by rfl) (by rfl))⟩,
  ⟨5006, .support (SupportBatch17.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok23 (by rfl) (by rfl))⟩,
  ⟨5007, .support (SupportBatch17.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok23 (by rfl) (by rfl))⟩,
  ⟨5008, .support (SupportBatch17.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok24 (by rfl) (by rfl))⟩,
  ⟨5009, .support (SupportBatch17.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok24 (by rfl) (by rfl))⟩,
  ⟨5010, .support (SupportBatch17.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok24 (by rfl) (by rfl))⟩,
  ⟨5011, .positive (stress1Chunk_sound StressBatch1.ok4 5011 (by decide))⟩,
  ⟨5012, .support (SupportBatch17.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok24 (by rfl) (by rfl))⟩,
  ⟨5013, .support (SupportBatch17.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok25 (by rfl) (by rfl))⟩,
  ⟨5014, .support (SupportBatch17.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok25 (by rfl) (by rfl))⟩,
  ⟨5015, .support (SupportBatch17.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok25 (by rfl) (by rfl))⟩,
  ⟨5016, .support (SupportBatch17.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok25 (by rfl) (by rfl))⟩,
  ⟨5017, .support (SupportBatch17.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok26 (by rfl) (by rfl))⟩,
  ⟨5018, .support (SupportBatch17.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok26 (by rfl) (by rfl))⟩,
  ⟨5019, .support (SupportBatch17.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok26 (by rfl) (by rfl))⟩,
  ⟨5020, .support (SupportBatch17.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok26 (by rfl) (by rfl))⟩,
  ⟨5021, .support (SupportBatch17.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok27 (by rfl) (by rfl))⟩,
  ⟨5022, .support (SupportBatch17.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok27 (by rfl) (by rfl))⟩,
  ⟨5023, .support (SupportBatch17.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok27 (by rfl) (by rfl))⟩,
  ⟨5024, .support (SupportBatch17.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok27 (by rfl) (by rfl))⟩,
  ⟨5025, .support (SupportBatch17.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok28 (by rfl) (by rfl))⟩,
  ⟨5026, .support (SupportBatch17.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok28 (by rfl) (by rfl))⟩,
  ⟨5027, .support (SupportBatch17.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok28 (by rfl) (by rfl))⟩,
  ⟨5028, .support (SupportBatch17.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok28 (by rfl) (by rfl))⟩,
  ⟨5029, .support (SupportBatch17.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok29 (by rfl) (by rfl))⟩,
  ⟨5030, .support (SupportBatch17.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok29 (by rfl) (by rfl))⟩,
  ⟨5031, .support (SupportBatch17.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok29 (by rfl) (by rfl))⟩,
  ⟨5032, .support (SupportBatch17.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok29 (by rfl) (by rfl))⟩,
  ⟨5033, .support (SupportBatch17.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok30 (by rfl) (by rfl))⟩,
  ⟨5034, .support (SupportBatch17.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok30 (by rfl) (by rfl))⟩,
  ⟨5035, .support (SupportBatch17.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok30 (by rfl) (by rfl))⟩,
  ⟨5036, .support (SupportBatch17.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok30 (by rfl) (by rfl))⟩,
  ⟨5037, .support (SupportBatch17.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok31 (by rfl) (by rfl))⟩,
  ⟨5038, .support (SupportBatch17.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok31 (by rfl) (by rfl))⟩,
  ⟨5039, .support (SupportBatch17.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok31 (by rfl) (by rfl))⟩,
  ⟨5040, .support (SupportBatch17.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok31 (by rfl) (by rfl))⟩,
  ⟨5041, .support (SupportBatch17.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok32 (by rfl) (by rfl))⟩,
  ⟨5042, .support (SupportBatch17.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok32 (by rfl) (by rfl))⟩,
  ⟨5043, .support (SupportBatch17.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok32 (by rfl) (by rfl))⟩,
  ⟨5044, .support (SupportBatch17.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok32 (by rfl) (by rfl))⟩,
  ⟨5045, .support (SupportBatch17.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok33 (by rfl) (by rfl))⟩,
  ⟨5046, .support (SupportBatch17.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok33 (by rfl) (by rfl))⟩,
  ⟨5047, .support (SupportBatch17.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok33 (by rfl) (by rfl))⟩,
  ⟨5048, .support (SupportBatch17.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok33 (by rfl) (by rfl))⟩,
  ⟨5049, .support (SupportBatch17.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok34 (by rfl) (by rfl))⟩,
  ⟨5050, .support (SupportBatch17.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok34 (by rfl) (by rfl))⟩,
  ⟨5051, .support (SupportBatch17.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok34 (by rfl) (by rfl))⟩,
  ⟨5052, .support (SupportBatch17.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok34 (by rfl) (by rfl))⟩,
  ⟨5053, .positive (stress1Chunk_sound StressBatch1.ok5 5053 (by decide))⟩,
  ⟨5054, .positive (stress1Chunk_sound StressBatch1.ok5 5054 (by decide))⟩,
  ⟨5055, .support (SupportBatch17.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok35 (by rfl) (by rfl))⟩,
  ⟨5056, .positive (stress1Chunk_sound StressBatch1.ok5 5056 (by decide))⟩,
  ⟨5057, .support (SupportBatch17.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok35 (by rfl) (by rfl))⟩,
  ⟨5058, .support (SupportBatch17.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok35 (by rfl) (by rfl))⟩,
  ⟨5059, .support (SupportBatch17.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok35 (by rfl) (by rfl))⟩,
  ⟨5060, .support (SupportBatch17.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok36 (by rfl) (by rfl))⟩,
  ⟨5061, .support (SupportBatch17.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block72.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block72.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes72
