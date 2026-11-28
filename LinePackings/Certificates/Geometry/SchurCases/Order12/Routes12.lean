module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block12
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes12
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨919, .support (SupportBatch3.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok23 (by rfl) (by rfl))⟩,
  ⟨920, .support (SupportBatch3.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨921, .support (SupportBatch3.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨922, .support (SupportBatch3.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨923, .support (SupportBatch3.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok24 (by rfl) (by rfl))⟩,
  ⟨924, .support (SupportBatch3.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨925, .support (SupportBatch3.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨929, .support (SupportBatch3.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok25 (by rfl) (by rfl))⟩,
  ⟨930, .support (SupportBatch3.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨931, .support (SupportBatch3.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨932, .support (SupportBatch3.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨933, .support (SupportBatch3.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok26 (by rfl) (by rfl))⟩,
  ⟨934, .support (SupportBatch3.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨935, .support (SupportBatch3.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨937, .support (SupportBatch3.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok27 (by rfl) (by rfl))⟩,
  ⟨941, .support (SupportBatch3.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨942, .support (SupportBatch3.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨943, .support (SupportBatch3.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨945, .support (SupportBatch3.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok28 (by rfl) (by rfl))⟩,
  ⟨946, .support (SupportBatch3.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨947, .support (SupportBatch3.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨948, .support (SupportBatch3.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨949, .support (SupportBatch3.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok29 (by rfl) (by rfl))⟩,
  ⟨951, .support (SupportBatch3.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨952, .support (SupportBatch3.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨953, .support (SupportBatch3.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨954, .support (SupportBatch3.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok30 (by rfl) (by rfl))⟩,
  ⟨955, .support (SupportBatch3.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨958, .support (SupportBatch3.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨959, .support (SupportBatch3.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨960, .support (SupportBatch3.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok31 (by rfl) (by rfl))⟩,
  ⟨961, .support (SupportBatch3.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨962, .support (SupportBatch3.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨963, .support (SupportBatch3.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨964, .support (SupportBatch3.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok32 (by rfl) (by rfl))⟩,
  ⟨965, .support (SupportBatch3.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨966, .support (SupportBatch3.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨967, .support (SupportBatch3.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨969, .support (SupportBatch3.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok33 (by rfl) (by rfl))⟩,
  ⟨970, .support (SupportBatch3.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨972, .support (SupportBatch3.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨973, .support (SupportBatch3.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨974, .support (SupportBatch3.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok34 (by rfl) (by rfl))⟩,
  ⟨975, .support (SupportBatch3.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok35 (by rfl) (by rfl))⟩,
  ⟨977, .support (SupportBatch3.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok35 (by rfl) (by rfl))⟩,
  ⟨978, .support (SupportBatch3.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok35 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block12.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block12.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes12
