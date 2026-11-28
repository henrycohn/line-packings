module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block120
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes120
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16918, .support (SupportBatch37.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok22 (by rfl) (by rfl))⟩,
  ⟨16919, .support (SupportBatch37.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok22 (by rfl) (by rfl))⟩,
  ⟨16920, .support (SupportBatch37.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok23 (by rfl) (by rfl))⟩,
  ⟨16921, .support (SupportBatch37.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok23 (by rfl) (by rfl))⟩,
  ⟨16925, .support (SupportBatch37.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok23 (by rfl) (by rfl))⟩,
  ⟨16944, .support (SupportBatch37.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok24 (by rfl) (by rfl))⟩,
  ⟨16946, .support (SupportBatch37.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok24 (by rfl) (by rfl))⟩,
  ⟨16947, .support (SupportBatch37.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok25 (by rfl) (by rfl))⟩,
  ⟨16948, .support (SupportBatch37.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok25 (by rfl) (by rfl))⟩,
  ⟨16949, .support (SupportBatch37.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok25 (by rfl) (by rfl))⟩,
  ⟨16951, .support (SupportBatch37.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok25 (by rfl) (by rfl))⟩,
  ⟨16956, .support (SupportBatch37.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok26 (by rfl) (by rfl))⟩,
  ⟨16957, .support (SupportBatch37.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok27 (by rfl) (by rfl))⟩,
  ⟨16959, .support (SupportBatch37.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok27 (by rfl) (by rfl))⟩,
  ⟨16963, .support (SupportBatch37.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok27 (by rfl) (by rfl))⟩,
  ⟨16964, .support (SupportBatch37.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok27 (by rfl) (by rfl))⟩,
  ⟨16965, .support (SupportBatch37.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok28 (by rfl) (by rfl))⟩,
  ⟨16967, .support (SupportBatch37.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok28 (by rfl) (by rfl))⟩,
  ⟨16968, .support (SupportBatch37.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok28 (by rfl) (by rfl))⟩,
  ⟨16970, .support (SupportBatch37.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok28 (by rfl) (by rfl))⟩,
  ⟨16971, .support (SupportBatch37.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok29 (by rfl) (by rfl))⟩,
  ⟨16972, .support (SupportBatch37.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok29 (by rfl) (by rfl))⟩,
  ⟨16974, .support (SupportBatch37.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok29 (by rfl) (by rfl))⟩,
  ⟨16976, .support (SupportBatch37.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok29 (by rfl) (by rfl))⟩,
  ⟨16978, .support (SupportBatch37.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok30 (by rfl) (by rfl))⟩,
  ⟨16979, .support (SupportBatch37.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok30 (by rfl) (by rfl))⟩,
  ⟨16980, .support (SupportBatch37.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok30 (by rfl) (by rfl))⟩,
  ⟨16981, .support (SupportBatch37.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok31 (by rfl) (by rfl))⟩,
  ⟨16982, .support (SupportBatch37.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok31 (by rfl) (by rfl))⟩,
  ⟨16983, .support (SupportBatch37.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok31 (by rfl) (by rfl))⟩,
  ⟨16984, .support (SupportBatch37.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok31 (by rfl) (by rfl))⟩,
  ⟨16985, .support (SupportBatch37.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok32 (by rfl) (by rfl))⟩,
  ⟨16986, .support (SupportBatch37.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok32 (by rfl) (by rfl))⟩,
  ⟨16989, .support (SupportBatch37.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok32 (by rfl) (by rfl))⟩,
  ⟨16992, .support (SupportBatch37.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok32 (by rfl) (by rfl))⟩,
  ⟨16993, .support (SupportBatch37.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok33 (by rfl) (by rfl))⟩,
  ⟨16994, .support (SupportBatch37.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok33 (by rfl) (by rfl))⟩,
  ⟨16995, .support (SupportBatch37.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok33 (by rfl) (by rfl))⟩,
  ⟨16997, .support (SupportBatch37.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok33 (by rfl) (by rfl))⟩,
  ⟨16998, .support (SupportBatch37.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok34 (by rfl) (by rfl))⟩,
  ⟨17000, .support (SupportBatch37.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok34 (by rfl) (by rfl))⟩,
  ⟨17001, .support (SupportBatch37.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block120.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block120.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes120
