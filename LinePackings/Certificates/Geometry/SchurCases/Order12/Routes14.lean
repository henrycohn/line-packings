module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block14
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch3
public import LinePackings.Certificates.Cases.Order12.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes14
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1054, .support (SupportBatch3.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨1055, .support (SupportBatch3.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨1057, .support (SupportBatch3.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨1058, .support (SupportBatch3.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨1059, .support (SupportBatch3.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨1062, .support (SupportBatch3.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨1063, .support (SupportBatch3.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨1064, .support (SupportBatch3.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨1069, .support (SupportBatch3.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨1071, .support (SupportBatch3.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨1072, .support (SupportBatch3.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨1082, .support (SupportBatch3.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok49 (by rfl) (by rfl))⟩,
  ⟨1085, .support (SupportBatch3.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok49 (by rfl) (by rfl))⟩,
  ⟨1095, .support (SupportBatch4.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok0 (by rfl) (by rfl))⟩,
  ⟨1097, .support (SupportBatch4.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok1 (by rfl) (by rfl))⟩,
  ⟨1104, .support (SupportBatch4.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok1 (by rfl) (by rfl))⟩,
  ⟨1108, .support (SupportBatch4.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨1109, .support (SupportBatch4.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨1110, .support (SupportBatch4.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨1112, .support (SupportBatch4.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨1113, .support (SupportBatch4.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨1115, .support (SupportBatch4.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨1123, .support (SupportBatch4.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨1125, .support (SupportBatch4.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨1126, .support (SupportBatch4.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨1132, .support (SupportBatch4.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨1140, .support (SupportBatch4.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨1141, .support (SupportBatch4.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨1146, .support (SupportBatch4.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨1149, .support (SupportBatch4.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨1154, .support (SupportBatch4.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨1160, .support (SupportBatch4.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨1163, .support (SupportBatch4.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block14.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block14.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes14
