module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block96
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch31

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes96
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15061, .support (SupportBatch31.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok19 (by rfl) (by rfl))⟩,
  ⟨15062, .positive (stress1Chunk_sound StressBatch2.ok4 15062 (by decide))⟩,
  ⟨15063, .support (SupportBatch31.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok20 (by rfl) (by rfl))⟩,
  ⟨15064, .support (SupportBatch31.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok20 (by rfl) (by rfl))⟩,
  ⟨15065, .support (SupportBatch31.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok20 (by rfl) (by rfl))⟩,
  ⟨15066, .support (SupportBatch31.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok20 (by rfl) (by rfl))⟩,
  ⟨15067, .positive (stress1Chunk_sound StressBatch2.ok4 15067 (by decide))⟩,
  ⟨15068, .support (SupportBatch31.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok21 (by rfl) (by rfl))⟩,
  ⟨15069, .support (SupportBatch31.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok21 (by rfl) (by rfl))⟩,
  ⟨15071, .support (SupportBatch31.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok21 (by rfl) (by rfl))⟩,
  ⟨15072, .support (SupportBatch31.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok21 (by rfl) (by rfl))⟩,
  ⟨15074, .support (SupportBatch31.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok22 (by rfl) (by rfl))⟩,
  ⟨15075, .support (SupportBatch31.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok22 (by rfl) (by rfl))⟩,
  ⟨15077, .support (SupportBatch31.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok22 (by rfl) (by rfl))⟩,
  ⟨15078, .support (SupportBatch31.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok22 (by rfl) (by rfl))⟩,
  ⟨15079, .support (SupportBatch31.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok23 (by rfl) (by rfl))⟩,
  ⟨15081, .support (SupportBatch31.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok23 (by rfl) (by rfl))⟩,
  ⟨15082, .support (SupportBatch31.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok23 (by rfl) (by rfl))⟩,
  ⟨15083, .support (SupportBatch31.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok23 (by rfl) (by rfl))⟩,
  ⟨15100, .support (SupportBatch31.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok24 (by rfl) (by rfl))⟩,
  ⟨15103, .support (SupportBatch31.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok24 (by rfl) (by rfl))⟩,
  ⟨15106, .support (SupportBatch31.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok24 (by rfl) (by rfl))⟩,
  ⟨15107, .support (SupportBatch31.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok25 (by rfl) (by rfl))⟩,
  ⟨15108, .support (SupportBatch31.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok25 (by rfl) (by rfl))⟩,
  ⟨15110, .support (SupportBatch31.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok25 (by rfl) (by rfl))⟩,
  ⟨15121, .positive (stress1Chunk_sound StressBatch2.ok4 15121 (by decide))⟩,
  ⟨15134, .support (SupportBatch31.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok25 (by rfl) (by rfl))⟩,
  ⟨15137, .support (SupportBatch31.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok26 (by rfl) (by rfl))⟩,
  ⟨15139, .support (SupportBatch31.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok26 (by rfl) (by rfl))⟩,
  ⟨15144, .support (SupportBatch31.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok26 (by rfl) (by rfl))⟩,
  ⟨15146, .support (SupportBatch31.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok26 (by rfl) (by rfl))⟩,
  ⟨15147, .support (SupportBatch31.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok27 (by rfl) (by rfl))⟩,
  ⟨15149, .support (SupportBatch31.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok27 (by rfl) (by rfl))⟩,
  ⟨15153, .positive (stress1Chunk_sound StressBatch2.ok4 15153 (by decide))⟩,
  ⟨15154, .support (SupportBatch31.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok27 (by rfl) (by rfl))⟩,
  ⟨15155, .support (SupportBatch31.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok27 (by rfl) (by rfl))⟩,
  ⟨15157, .support (SupportBatch31.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok28 (by rfl) (by rfl))⟩,
  ⟨15161, .support (SupportBatch31.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok28 (by rfl) (by rfl))⟩,
  ⟨15162, .support (SupportBatch31.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok28 (by rfl) (by rfl))⟩,
  ⟨15164, .support (SupportBatch31.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok28 (by rfl) (by rfl))⟩,
  ⟨15166, .support (SupportBatch31.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok29 (by rfl) (by rfl))⟩,
  ⟨15169, .support (SupportBatch31.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok29 (by rfl) (by rfl))⟩,
  ⟨15173, .support (SupportBatch31.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok29 (by rfl) (by rfl))⟩,
  ⟨15180, .support (SupportBatch31.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok29 (by rfl) (by rfl))⟩,
  ⟨15181, .support (SupportBatch31.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok30 (by rfl) (by rfl))⟩,
  ⟨15183, .support (SupportBatch31.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok30 (by rfl) (by rfl))⟩,
  ⟨15186, .support (SupportBatch31.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok30 (by rfl) (by rfl))⟩,
  ⟨15187, .support (SupportBatch31.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok30 (by rfl) (by rfl))⟩,
  ⟨15189, .support (SupportBatch31.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok31 (by rfl) (by rfl))⟩,
  ⟨15192, .support (SupportBatch31.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok31 (by rfl) (by rfl))⟩,
  ⟨15211, .support (SupportBatch31.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok31 (by rfl) (by rfl))⟩,
  ⟨15213, .support (SupportBatch31.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok31 (by rfl) (by rfl))⟩,
  ⟨15215, .support (SupportBatch31.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok32 (by rfl) (by rfl))⟩,
  ⟨15216, .support (SupportBatch31.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok32 (by rfl) (by rfl))⟩,
  ⟨15218, .support (SupportBatch31.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok32 (by rfl) (by rfl))⟩,
  ⟨15219, .support (SupportBatch31.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok32 (by rfl) (by rfl))⟩,
  ⟨15221, .support (SupportBatch31.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok33 (by rfl) (by rfl))⟩,
  ⟨15225, .support (SupportBatch31.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok33 (by rfl) (by rfl))⟩,
  ⟨15227, .support (SupportBatch31.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok33 (by rfl) (by rfl))⟩,
  ⟨15229, .positive (stress1Chunk_sound StressBatch2.ok4 15229 (by decide))⟩,
  ⟨15230, .support (SupportBatch31.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok33 (by rfl) (by rfl))⟩,
  ⟨15231, .support (SupportBatch31.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok34 (by rfl) (by rfl))⟩,
  ⟨15236, .support (SupportBatch31.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok34 (by rfl) (by rfl))⟩,
  ⟨15238, .support (SupportBatch31.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok34 (by rfl) (by rfl))⟩,
  ⟨15239, .support (SupportBatch31.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok35 (by rfl) (by rfl))⟩,
  ⟨15240, .support (SupportBatch31.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok35 (by rfl) (by rfl))⟩,
  ⟨15242, .support (SupportBatch31.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok35 (by rfl) (by rfl))⟩,
  ⟨15243, .positive (stress1Chunk_sound StressBatch2.ok4 15243 (by decide))⟩,
  ⟨15244, .support (SupportBatch31.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok35 (by rfl) (by rfl))⟩,
  ⟨15245, .support (SupportBatch31.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok36 (by rfl) (by rfl))⟩,
  ⟨15246, .support (SupportBatch31.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block96.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block96.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes96
