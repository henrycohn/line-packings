module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block15
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes15
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1164, .support (SupportBatch4.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨1166, .support (SupportBatch4.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨1168, .support (SupportBatch4.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨1169, .support (SupportBatch4.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨1170, .support (SupportBatch4.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨1172, .support (SupportBatch4.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨1173, .support (SupportBatch4.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨1174, .support (SupportBatch4.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨1176, .support (SupportBatch4.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨1181, .support (SupportBatch4.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨1182, .support (SupportBatch4.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨1183, .support (SupportBatch4.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok9 (by rfl) (by rfl))⟩,
  ⟨1184, .support (SupportBatch4.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok9 (by rfl) (by rfl))⟩,
  ⟨1186, .support (SupportBatch4.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok9 (by rfl) (by rfl))⟩,
  ⟨1187, .support (SupportBatch4.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok9 (by rfl) (by rfl))⟩,
  ⟨1188, .support (SupportBatch4.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok10 (by rfl) (by rfl))⟩,
  ⟨1196, .support (SupportBatch4.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok11 (by rfl) (by rfl))⟩,
  ⟨1197, .support (SupportBatch4.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok11 (by rfl) (by rfl))⟩,
  ⟨1199, .support (SupportBatch4.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok11 (by rfl) (by rfl))⟩,
  ⟨1200, .support (SupportBatch4.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok11 (by rfl) (by rfl))⟩,
  ⟨1204, .support (SupportBatch4.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok12 (by rfl) (by rfl))⟩,
  ⟨1205, .support (SupportBatch4.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok12 (by rfl) (by rfl))⟩,
  ⟨1207, .support (SupportBatch4.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok12 (by rfl) (by rfl))⟩,
  ⟨1208, .support (SupportBatch4.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok13 (by rfl) (by rfl))⟩,
  ⟨1212, .support (SupportBatch4.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok13 (by rfl) (by rfl))⟩,
  ⟨1215, .support (SupportBatch4.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok13 (by rfl) (by rfl))⟩,
  ⟨1216, .support (SupportBatch4.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok13 (by rfl) (by rfl))⟩,
  ⟨1217, .support (SupportBatch4.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok14 (by rfl) (by rfl))⟩,
  ⟨1218, .support (SupportBatch4.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok14 (by rfl) (by rfl))⟩,
  ⟨1220, .support (SupportBatch4.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok14 (by rfl) (by rfl))⟩,
  ⟨1221, .support (SupportBatch4.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok14 (by rfl) (by rfl))⟩,
  ⟨1227, .support (SupportBatch4.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok15 (by rfl) (by rfl))⟩,
  ⟨1229, .support (SupportBatch4.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok15 (by rfl) (by rfl))⟩,
  ⟨1232, .support (SupportBatch4.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok15 (by rfl) (by rfl))⟩,
  ⟨1235, .support (SupportBatch4.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok15 (by rfl) (by rfl))⟩,
  ⟨1236, .support (SupportBatch4.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok16 (by rfl) (by rfl))⟩,
  ⟨1237, .support (SupportBatch4.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok16 (by rfl) (by rfl))⟩,
  ⟨1238, .support (SupportBatch4.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok16 (by rfl) (by rfl))⟩,
  ⟨1240, .support (SupportBatch4.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok16 (by rfl) (by rfl))⟩,
  ⟨1241, .support (SupportBatch4.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok17 (by rfl) (by rfl))⟩,
  ⟨1243, .support (SupportBatch4.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok17 (by rfl) (by rfl))⟩,
  ⟨1244, .support (SupportBatch4.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok17 (by rfl) (by rfl))⟩,
  ⟨1246, .support (SupportBatch4.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block15.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block15.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes15
