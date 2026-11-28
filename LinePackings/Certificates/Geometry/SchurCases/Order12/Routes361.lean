module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block361
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch72

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes361
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19969, .support (SupportBatch72.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok8 (by rfl) (by rfl))⟩,
  ⟨19971, .support (SupportBatch72.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok8 (by rfl) (by rfl))⟩,
  ⟨19972, .support (SupportBatch72.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok8 (by rfl) (by rfl))⟩,
  ⟨19973, .support (SupportBatch72.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok9 (by rfl) (by rfl))⟩,
  ⟨19974, .support (SupportBatch72.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok9 (by rfl) (by rfl))⟩,
  ⟨19975, .support (SupportBatch72.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok9 (by rfl) (by rfl))⟩,
  ⟨19976, .support (SupportBatch72.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok9 (by rfl) (by rfl))⟩,
  ⟨19977, .support (SupportBatch72.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok10 (by rfl) (by rfl))⟩,
  ⟨19978, .support (SupportBatch72.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok10 (by rfl) (by rfl))⟩,
  ⟨19979, .support (SupportBatch72.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok10 (by rfl) (by rfl))⟩,
  ⟨19981, .support (SupportBatch72.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok10 (by rfl) (by rfl))⟩,
  ⟨19982, .support (SupportBatch72.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok11 (by rfl) (by rfl))⟩,
  ⟨19983, .support (SupportBatch72.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok11 (by rfl) (by rfl))⟩,
  ⟨19984, .support (SupportBatch72.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok11 (by rfl) (by rfl))⟩,
  ⟨19985, .support (SupportBatch72.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok11 (by rfl) (by rfl))⟩,
  ⟨19986, .support (SupportBatch72.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok12 (by rfl) (by rfl))⟩,
  ⟨19987, .support (SupportBatch72.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok12 (by rfl) (by rfl))⟩,
  ⟨19988, .support (SupportBatch72.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok12 (by rfl) (by rfl))⟩,
  ⟨19993, .support (SupportBatch72.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok13 (by rfl) (by rfl))⟩,
  ⟨19995, .support (SupportBatch72.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok13 (by rfl) (by rfl))⟩,
  ⟨19997, .support (SupportBatch72.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok14 (by rfl) (by rfl))⟩,
  ⟨20001, .support (SupportBatch72.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok14 (by rfl) (by rfl))⟩,
  ⟨20011, .support (SupportBatch72.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok14 (by rfl) (by rfl))⟩,
  ⟨20013, .support (SupportBatch72.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok15 (by rfl) (by rfl))⟩,
  ⟨20016, .support (SupportBatch72.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok15 (by rfl) (by rfl))⟩,
  ⟨20020, .support (SupportBatch72.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok15 (by rfl) (by rfl))⟩,
  ⟨20021, .support (SupportBatch72.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block361.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block361.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes361
