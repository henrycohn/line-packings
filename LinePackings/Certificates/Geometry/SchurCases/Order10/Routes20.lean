module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block20
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes20
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨1841, .support (SupportBatch2.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨1845, .support (SupportBatch2.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨1847, .support (SupportBatch2.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨1853, .support (SupportBatch2.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨1860, .support (SupportBatch2.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨1864, .support (SupportBatch2.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨1878, .support (SupportBatch2.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨1880, .support (SupportBatch2.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨1892, .support (SupportBatch2.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨1894, .support (SupportBatch2.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨1895, .support (SupportBatch2.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨1897, .support (SupportBatch2.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨1906, .support (SupportBatch2.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨1908, .support (SupportBatch2.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨1921, .support (SupportBatch2.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨2008, .support (SupportBatch2.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨2009, .support (SupportBatch2.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨2011, .support (SupportBatch2.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨2013, .support (SupportBatch2.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨2014, .positive (stress1Chunk_sound StressBatch0.ok6 2014 (by decide))⟩,
  ⟨2015, .support (SupportBatch2.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨2016, .support (SupportBatch2.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨2020, .support (SupportBatch2.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨2021, .support (SupportBatch2.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block20.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block20.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes20
