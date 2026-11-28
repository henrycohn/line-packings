module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block27
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes27
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2149, .support (SupportBatch7.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok16 (by rfl) (by rfl))⟩,
  ⟨2150, .support (SupportBatch7.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok17 (by rfl) (by rfl))⟩,
  ⟨2151, .support (SupportBatch7.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok17 (by rfl) (by rfl))⟩,
  ⟨2152, .support (SupportBatch7.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok17 (by rfl) (by rfl))⟩,
  ⟨2153, .support (SupportBatch7.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok17 (by rfl) (by rfl))⟩,
  ⟨2155, .support (SupportBatch7.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok18 (by rfl) (by rfl))⟩,
  ⟨2156, .support (SupportBatch7.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok18 (by rfl) (by rfl))⟩,
  ⟨2157, .support (SupportBatch7.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok18 (by rfl) (by rfl))⟩,
  ⟨2158, .support (SupportBatch7.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok18 (by rfl) (by rfl))⟩,
  ⟨2159, .positive (stress1Chunk_sound StressBatch0.ok14 2159 (by decide))⟩,
  ⟨2160, .support (SupportBatch7.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok19 (by rfl) (by rfl))⟩,
  ⟨2161, .support (SupportBatch7.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok19 (by rfl) (by rfl))⟩,
  ⟨2162, .support (SupportBatch7.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok19 (by rfl) (by rfl))⟩,
  ⟨2163, .support (SupportBatch7.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok19 (by rfl) (by rfl))⟩,
  ⟨2164, .support (SupportBatch7.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok20 (by rfl) (by rfl))⟩,
  ⟨2165, .support (SupportBatch7.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok20 (by rfl) (by rfl))⟩,
  ⟨2166, .positive (stress1Chunk_sound StressBatch0.ok14 2166 (by decide))⟩,
  ⟨2167, .support (SupportBatch7.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok20 (by rfl) (by rfl))⟩,
  ⟨2168, .support (SupportBatch7.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok20 (by rfl) (by rfl))⟩,
  ⟨2169, .support (SupportBatch7.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok21 (by rfl) (by rfl))⟩,
  ⟨2170, .support (SupportBatch7.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok21 (by rfl) (by rfl))⟩,
  ⟨2171, .support (SupportBatch7.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok21 (by rfl) (by rfl))⟩,
  ⟨2172, .support (SupportBatch7.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok21 (by rfl) (by rfl))⟩,
  ⟨2173, .support (SupportBatch7.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok22 (by rfl) (by rfl))⟩,
  ⟨2174, .support (SupportBatch7.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok22 (by rfl) (by rfl))⟩,
  ⟨2176, .support (SupportBatch7.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok22 (by rfl) (by rfl))⟩,
  ⟨2177, .support (SupportBatch7.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok22 (by rfl) (by rfl))⟩,
  ⟨2179, .support (SupportBatch7.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok23 (by rfl) (by rfl))⟩,
  ⟨2180, .support (SupportBatch7.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok23 (by rfl) (by rfl))⟩,
  ⟨2181, .support (SupportBatch7.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok23 (by rfl) (by rfl))⟩,
  ⟨2184, .support (SupportBatch7.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok23 (by rfl) (by rfl))⟩,
  ⟨2185, .support (SupportBatch7.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok24 (by rfl) (by rfl))⟩,
  ⟨2186, .support (SupportBatch7.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok24 (by rfl) (by rfl))⟩,
  ⟨2187, .support (SupportBatch7.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok24 (by rfl) (by rfl))⟩,
  ⟨2189, .support (SupportBatch7.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok25 (by rfl) (by rfl))⟩,
  ⟨2190, .support (SupportBatch7.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok25 (by rfl) (by rfl))⟩,
  ⟨2191, .support (SupportBatch7.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok25 (by rfl) (by rfl))⟩,
  ⟨2192, .support (SupportBatch7.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok25 (by rfl) (by rfl))⟩,
  ⟨2193, .support (SupportBatch7.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok26 (by rfl) (by rfl))⟩,
  ⟨2194, .support (SupportBatch7.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok26 (by rfl) (by rfl))⟩,
  ⟨2195, .support (SupportBatch7.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok26 (by rfl) (by rfl))⟩,
  ⟨2196, .support (SupportBatch7.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok26 (by rfl) (by rfl))⟩,
  ⟨2198, .support (SupportBatch7.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok27 (by rfl) (by rfl))⟩,
  ⟨2199, .support (SupportBatch7.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok27 (by rfl) (by rfl))⟩,
  ⟨2200, .support (SupportBatch7.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok27 (by rfl) (by rfl))⟩,
  ⟨2201, .support (SupportBatch7.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok27 (by rfl) (by rfl))⟩,
  ⟨2202, .support (SupportBatch7.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok28 (by rfl) (by rfl))⟩,
  ⟨2203, .support (SupportBatch7.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok28 (by rfl) (by rfl))⟩,
  ⟨2204, .support (SupportBatch7.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok28 (by rfl) (by rfl))⟩,
  ⟨2205, .support (SupportBatch7.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block27.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block27.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes27
