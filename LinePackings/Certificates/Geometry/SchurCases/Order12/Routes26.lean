module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block26
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes26
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2108, .support (SupportBatch7.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨2109, .support (SupportBatch7.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨2110, .support (SupportBatch7.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨2112, .support (SupportBatch7.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨2113, .support (SupportBatch7.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok8 (by rfl) (by rfl))⟩,
  ⟨2114, .support (SupportBatch7.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨2115, .support (SupportBatch7.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨2116, .support (SupportBatch7.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨2118, .support (SupportBatch7.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok9 (by rfl) (by rfl))⟩,
  ⟨2119, .support (SupportBatch7.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨2120, .support (SupportBatch7.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨2121, .support (SupportBatch7.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨2122, .support (SupportBatch7.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok10 (by rfl) (by rfl))⟩,
  ⟨2124, .support (SupportBatch7.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨2125, .support (SupportBatch7.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨2127, .support (SupportBatch7.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨2128, .support (SupportBatch7.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok11 (by rfl) (by rfl))⟩,
  ⟨2129, .support (SupportBatch7.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨2130, .support (SupportBatch7.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨2131, .support (SupportBatch7.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨2132, .support (SupportBatch7.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok12 (by rfl) (by rfl))⟩,
  ⟨2133, .support (SupportBatch7.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨2134, .support (SupportBatch7.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨2135, .support (SupportBatch7.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨2136, .support (SupportBatch7.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok13 (by rfl) (by rfl))⟩,
  ⟨2137, .support (SupportBatch7.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨2138, .support (SupportBatch7.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨2139, .support (SupportBatch7.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨2140, .support (SupportBatch7.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok14 (by rfl) (by rfl))⟩,
  ⟨2141, .support (SupportBatch7.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨2142, .support (SupportBatch7.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨2143, .support (SupportBatch7.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨2144, .support (SupportBatch7.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok15 (by rfl) (by rfl))⟩,
  ⟨2145, .support (SupportBatch7.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok16 (by rfl) (by rfl))⟩,
  ⟨2146, .support (SupportBatch7.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok16 (by rfl) (by rfl))⟩,
  ⟨2148, .support (SupportBatch7.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block26.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block26.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes26
