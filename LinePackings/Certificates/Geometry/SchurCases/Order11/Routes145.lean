module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block145
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes145
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨20223, .support (SupportBatch44.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok6 (by rfl) (by rfl))⟩,
  ⟨20225, .support (SupportBatch44.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok6 (by rfl) (by rfl))⟩,
  ⟨20226, .support (SupportBatch44.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok6 (by rfl) (by rfl))⟩,
  ⟨20231, .support (SupportBatch44.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok7 (by rfl) (by rfl))⟩,
  ⟨20239, .support (SupportBatch44.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok7 (by rfl) (by rfl))⟩,
  ⟨20255, .support (SupportBatch44.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok7 (by rfl) (by rfl))⟩,
  ⟨20267, .support (SupportBatch44.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok7 (by rfl) (by rfl))⟩,
  ⟨20269, .support (SupportBatch44.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok8 (by rfl) (by rfl))⟩,
  ⟨20300, .support (SupportBatch44.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok8 (by rfl) (by rfl))⟩,
  ⟨20304, .support (SupportBatch44.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok8 (by rfl) (by rfl))⟩,
  ⟨20315, .support (SupportBatch44.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok8 (by rfl) (by rfl))⟩,
  ⟨20342, .support (SupportBatch44.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok9 (by rfl) (by rfl))⟩,
  ⟨20344, .support (SupportBatch44.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok9 (by rfl) (by rfl))⟩,
  ⟨20348, .support (SupportBatch44.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok9 (by rfl) (by rfl))⟩,
  ⟨20353, .support (SupportBatch44.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok9 (by rfl) (by rfl))⟩,
  ⟨20372, .support (SupportBatch44.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok10 (by rfl) (by rfl))⟩,
  ⟨20376, .support (SupportBatch44.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok10 (by rfl) (by rfl))⟩,
  ⟨20394, .support (SupportBatch44.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok10 (by rfl) (by rfl))⟩,
  ⟨20427, .support (SupportBatch44.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok10 (by rfl) (by rfl))⟩,
  ⟨20448, .support (SupportBatch44.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok11 (by rfl) (by rfl))⟩,
  ⟨20503, .support (SupportBatch44.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok11 (by rfl) (by rfl))⟩,
  ⟨20507, .support (SupportBatch44.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok11 (by rfl) (by rfl))⟩,
  ⟨20508, .support (SupportBatch44.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok11 (by rfl) (by rfl))⟩,
  ⟨20528, .support (SupportBatch44.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok12 (by rfl) (by rfl))⟩,
  ⟨20534, .support (SupportBatch44.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok12 (by rfl) (by rfl))⟩,
  ⟨20549, .support (SupportBatch44.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok12 (by rfl) (by rfl))⟩,
  ⟨20550, .support (SupportBatch44.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok12 (by rfl) (by rfl))⟩,
  ⟨20552, .support (SupportBatch44.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok13 (by rfl) (by rfl))⟩,
  ⟨20554, .support (SupportBatch44.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok13 (by rfl) (by rfl))⟩,
  ⟨20556, .support (SupportBatch44.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok13 (by rfl) (by rfl))⟩,
  ⟨20557, .support (SupportBatch44.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok13 (by rfl) (by rfl))⟩,
  ⟨20558, .support (SupportBatch44.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok14 (by rfl) (by rfl))⟩,
  ⟨20560, .support (SupportBatch44.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok14 (by rfl) (by rfl))⟩,
  ⟨20562, .support (SupportBatch44.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok14 (by rfl) (by rfl))⟩,
  ⟨20566, .support (SupportBatch44.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok15 (by rfl) (by rfl))⟩,
  ⟨20587, .support (SupportBatch44.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok15 (by rfl) (by rfl))⟩,
  ⟨20588, .support (SupportBatch44.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok15 (by rfl) (by rfl))⟩,
  ⟨20592, .support (SupportBatch44.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok15 (by rfl) (by rfl))⟩,
  ⟨20595, .support (SupportBatch44.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok16 (by rfl) (by rfl))⟩,
  ⟨20599, .support (SupportBatch44.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok16 (by rfl) (by rfl))⟩,
  ⟨20601, .support (SupportBatch44.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok16 (by rfl) (by rfl))⟩,
  ⟨20605, .support (SupportBatch44.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok16 (by rfl) (by rfl))⟩,
  ⟨20615, .support (SupportBatch44.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok17 (by rfl) (by rfl))⟩,
  ⟨20620, .support (SupportBatch44.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok18 (by rfl) (by rfl))⟩,
  ⟨20628, .support (SupportBatch44.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok18 (by rfl) (by rfl))⟩,
  ⟨20660, .support (SupportBatch44.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok18 (by rfl) (by rfl))⟩,
  ⟨20676, .support (SupportBatch44.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok18 (by rfl) (by rfl))⟩,
  ⟨20695, .support (SupportBatch44.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok19 (by rfl) (by rfl))⟩,
  ⟨20702, .support (SupportBatch44.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok19 (by rfl) (by rfl))⟩,
  ⟨20703, .support (SupportBatch44.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok19 (by rfl) (by rfl))⟩,
  ⟨20717, .support (SupportBatch44.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block145.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block145.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes145
