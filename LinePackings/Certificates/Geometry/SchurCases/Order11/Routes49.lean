module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block49
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch17

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes49
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨8977, .support (SupportBatch17.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok0 (by rfl) (by rfl))⟩,
  ⟨8978, .support (SupportBatch17.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok0 (by rfl) (by rfl))⟩,
  ⟨8979, .support (SupportBatch17.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok1 (by rfl) (by rfl))⟩,
  ⟨8980, .support (SupportBatch17.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok1 (by rfl) (by rfl))⟩,
  ⟨8982, .support (SupportBatch17.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok1 (by rfl) (by rfl))⟩,
  ⟨8984, .support (SupportBatch17.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok2 (by rfl) (by rfl))⟩,
  ⟨8988, .support (SupportBatch17.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok2 (by rfl) (by rfl))⟩,
  ⟨8989, .support (SupportBatch17.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok2 (by rfl) (by rfl))⟩,
  ⟨8990, .support (SupportBatch17.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok2 (by rfl) (by rfl))⟩,
  ⟨8993, .support (SupportBatch17.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok3 (by rfl) (by rfl))⟩,
  ⟨8994, .support (SupportBatch17.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok3 (by rfl) (by rfl))⟩,
  ⟨8996, .support (SupportBatch17.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok3 (by rfl) (by rfl))⟩,
  ⟨9024, .support (SupportBatch17.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok3 (by rfl) (by rfl))⟩,
  ⟨9025, .support (SupportBatch17.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok4 (by rfl) (by rfl))⟩,
  ⟨9026, .support (SupportBatch17.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok4 (by rfl) (by rfl))⟩,
  ⟨9027, .support (SupportBatch17.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok4 (by rfl) (by rfl))⟩,
  ⟨9028, .support (SupportBatch17.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok4 (by rfl) (by rfl))⟩,
  ⟨9030, .support (SupportBatch17.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok5 (by rfl) (by rfl))⟩,
  ⟨9031, .support (SupportBatch17.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok5 (by rfl) (by rfl))⟩,
  ⟨9032, .support (SupportBatch17.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok5 (by rfl) (by rfl))⟩,
  ⟨9035, .support (SupportBatch17.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok5 (by rfl) (by rfl))⟩,
  ⟨9037, .support (SupportBatch17.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok6 (by rfl) (by rfl))⟩,
  ⟨9041, .support (SupportBatch17.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok6 (by rfl) (by rfl))⟩,
  ⟨9042, .support (SupportBatch17.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok6 (by rfl) (by rfl))⟩,
  ⟨9046, .support (SupportBatch17.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok6 (by rfl) (by rfl))⟩,
  ⟨9047, .support (SupportBatch17.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok7 (by rfl) (by rfl))⟩,
  ⟨9051, .support (SupportBatch17.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok7 (by rfl) (by rfl))⟩,
  ⟨9061, .support (SupportBatch17.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok7 (by rfl) (by rfl))⟩,
  ⟨9063, .support (SupportBatch17.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok8 (by rfl) (by rfl))⟩,
  ⟨9065, .support (SupportBatch17.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok8 (by rfl) (by rfl))⟩,
  ⟨9070, .support (SupportBatch17.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok8 (by rfl) (by rfl))⟩,
  ⟨9071, .support (SupportBatch17.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok8 (by rfl) (by rfl))⟩,
  ⟨9072, .support (SupportBatch17.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok9 (by rfl) (by rfl))⟩,
  ⟨9073, .support (SupportBatch17.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok9 (by rfl) (by rfl))⟩,
  ⟨9077, .support (SupportBatch17.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok9 (by rfl) (by rfl))⟩,
  ⟨9096, .support (SupportBatch17.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok9 (by rfl) (by rfl))⟩,
  ⟨9097, .support (SupportBatch17.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok10 (by rfl) (by rfl))⟩,
  ⟨9098, .support (SupportBatch17.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok10 (by rfl) (by rfl))⟩,
  ⟨9100, .support (SupportBatch17.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok10 (by rfl) (by rfl))⟩,
  ⟨9101, .support (SupportBatch17.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok10 (by rfl) (by rfl))⟩,
  ⟨9103, .support (SupportBatch17.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok11 (by rfl) (by rfl))⟩,
  ⟨9105, .support (SupportBatch17.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok11 (by rfl) (by rfl))⟩,
  ⟨9106, .support (SupportBatch17.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok11 (by rfl) (by rfl))⟩,
  ⟨9110, .support (SupportBatch17.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok11 (by rfl) (by rfl))⟩,
  ⟨9115, .support (SupportBatch17.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok12 (by rfl) (by rfl))⟩,
  ⟨9121, .support (SupportBatch17.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok12 (by rfl) (by rfl))⟩,
  ⟨9134, .support (SupportBatch17.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok12 (by rfl) (by rfl))⟩,
  ⟨9139, .support (SupportBatch17.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok12 (by rfl) (by rfl))⟩,
  ⟨9141, .support (SupportBatch17.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok13 (by rfl) (by rfl))⟩,
  ⟨9159, .support (SupportBatch17.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok13 (by rfl) (by rfl))⟩,
  ⟨9162, .support (SupportBatch17.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok13 (by rfl) (by rfl))⟩,
  ⟨9163, .support (SupportBatch17.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok13 (by rfl) (by rfl))⟩,
  ⟨9164, .support (SupportBatch17.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok14 (by rfl) (by rfl))⟩,
  ⟨9166, .support (SupportBatch17.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok14 (by rfl) (by rfl))⟩,
  ⟨9167, .support (SupportBatch17.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok14 (by rfl) (by rfl))⟩,
  ⟨9170, .support (SupportBatch17.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok14 (by rfl) (by rfl))⟩,
  ⟨9172, .support (SupportBatch17.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok15 (by rfl) (by rfl))⟩,
  ⟨9173, .support (SupportBatch17.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok15 (by rfl) (by rfl))⟩,
  ⟨9190, .support (SupportBatch17.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok15 (by rfl) (by rfl))⟩,
  ⟨9192, .support (SupportBatch17.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok15 (by rfl) (by rfl))⟩,
  ⟨9197, .support (SupportBatch17.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok16 (by rfl) (by rfl))⟩,
  ⟨9224, .support (SupportBatch17.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok16 (by rfl) (by rfl))⟩,
  ⟨9225, .support (SupportBatch17.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok17 (by rfl) (by rfl))⟩,
  ⟨9226, .support (SupportBatch17.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok17 (by rfl) (by rfl))⟩,
  ⟨9228, .support (SupportBatch17.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok17 (by rfl) (by rfl))⟩,
  ⟨9230, .support (SupportBatch17.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok17 (by rfl) (by rfl))⟩,
  ⟨9231, .support (SupportBatch17.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok18 (by rfl) (by rfl))⟩,
  ⟨9232, .support (SupportBatch17.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok18 (by rfl) (by rfl))⟩,
  ⟨9233, .support (SupportBatch17.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok18 (by rfl) (by rfl))⟩,
  ⟨9234, .support (SupportBatch17.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok18 (by rfl) (by rfl))⟩,
  ⟨9236, .support (SupportBatch17.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block49.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block49.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes49
