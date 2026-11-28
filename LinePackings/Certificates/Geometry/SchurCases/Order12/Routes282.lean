module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block282
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch59

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes282
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨16486, .support (SupportBatch59.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok6 (by rfl) (by rfl))⟩,
  ⟨16487, .support (SupportBatch59.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok6 (by rfl) (by rfl))⟩,
  ⟨16489, .support (SupportBatch59.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok6 (by rfl) (by rfl))⟩,
  ⟨16492, .support (SupportBatch59.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok7 (by rfl) (by rfl))⟩,
  ⟨16494, .support (SupportBatch59.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok7 (by rfl) (by rfl))⟩,
  ⟨16496, .support (SupportBatch59.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok7 (by rfl) (by rfl))⟩,
  ⟨16497, .support (SupportBatch59.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok8 (by rfl) (by rfl))⟩,
  ⟨16498, .support (SupportBatch59.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok8 (by rfl) (by rfl))⟩,
  ⟨16503, .support (SupportBatch59.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok8 (by rfl) (by rfl))⟩,
  ⟨16504, .support (SupportBatch59.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok8 (by rfl) (by rfl))⟩,
  ⟨16505, .support (SupportBatch59.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok9 (by rfl) (by rfl))⟩,
  ⟨16508, .support (SupportBatch59.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok9 (by rfl) (by rfl))⟩,
  ⟨16509, .support (SupportBatch59.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok9 (by rfl) (by rfl))⟩,
  ⟨16511, .support (SupportBatch59.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok9 (by rfl) (by rfl))⟩,
  ⟨16513, .support (SupportBatch59.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok10 (by rfl) (by rfl))⟩,
  ⟨16514, .support (SupportBatch59.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok10 (by rfl) (by rfl))⟩,
  ⟨16521, .support (SupportBatch59.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok10 (by rfl) (by rfl))⟩,
  ⟨16523, .support (SupportBatch59.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok10 (by rfl) (by rfl))⟩,
  ⟨16528, .support (SupportBatch59.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok11 (by rfl) (by rfl))⟩,
  ⟨16535, .support (SupportBatch59.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok11 (by rfl) (by rfl))⟩,
  ⟨16537, .support (SupportBatch59.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok11 (by rfl) (by rfl))⟩,
  ⟨16538, .support (SupportBatch59.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok11 (by rfl) (by rfl))⟩,
  ⟨16546, .support (SupportBatch59.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok12 (by rfl) (by rfl))⟩,
  ⟨16550, .support (SupportBatch59.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok12 (by rfl) (by rfl))⟩,
  ⟨16552, .support (SupportBatch59.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok13 (by rfl) (by rfl))⟩,
  ⟨16554, .support (SupportBatch59.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok13 (by rfl) (by rfl))⟩,
  ⟨16570, .support (SupportBatch59.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok13 (by rfl) (by rfl))⟩,
  ⟨16574, .support (SupportBatch59.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok13 (by rfl) (by rfl))⟩,
  ⟨16576, .support (SupportBatch59.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok14 (by rfl) (by rfl))⟩,
  ⟨16577, .support (SupportBatch59.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok14 (by rfl) (by rfl))⟩,
  ⟨16578, .support (SupportBatch59.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok14 (by rfl) (by rfl))⟩,
  ⟨16583, .support (SupportBatch59.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok14 (by rfl) (by rfl))⟩,
  ⟨16587, .support (SupportBatch59.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok15 (by rfl) (by rfl))⟩,
  ⟨16589, .support (SupportBatch59.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch59.ok15 (by rfl) (by rfl))⟩,
  ⟨16591, .support (SupportBatch59.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch59.ok15 (by rfl) (by rfl))⟩,
  ⟨16594, .support (SupportBatch59.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch59.ok15 (by rfl) (by rfl))⟩,
  ⟨16596, .support (SupportBatch59.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch59.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block282.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block282.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes282
