module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block24
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes24
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2011, .support (SupportBatch6.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨2012, .positive (stress1Chunk_sound StressBatch0.ok13 2012 (by decide))⟩,
  ⟨2013, .support (SupportBatch6.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨2014, .support (SupportBatch6.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok36 (by rfl) (by rfl))⟩,
  ⟨2015, .support (SupportBatch6.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨2016, .support (SupportBatch6.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨2017, .support (SupportBatch6.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨2018, .positive (stress1Chunk_sound StressBatch0.ok13 2018 (by decide))⟩,
  ⟨2019, .support (SupportBatch6.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok37 (by rfl) (by rfl))⟩,
  ⟨2020, .support (SupportBatch6.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨2021, .support (SupportBatch6.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨2022, .support (SupportBatch6.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨2023, .support (SupportBatch6.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok38 (by rfl) (by rfl))⟩,
  ⟨2024, .support (SupportBatch6.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨2025, .support (SupportBatch6.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨2026, .support (SupportBatch6.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨2027, .support (SupportBatch6.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok39 (by rfl) (by rfl))⟩,
  ⟨2028, .support (SupportBatch6.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨2029, .support (SupportBatch6.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨2030, .support (SupportBatch6.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨2031, .support (SupportBatch6.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok40 (by rfl) (by rfl))⟩,
  ⟨2032, .positive (stress1Chunk_sound StressBatch0.ok13 2032 (by decide))⟩,
  ⟨2033, .positive (stress1Chunk_sound StressBatch0.ok13 2033 (by decide))⟩,
  ⟨2034, .support (SupportBatch6.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨2035, .support (SupportBatch6.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨2036, .support (SupportBatch6.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨2037, .support (SupportBatch6.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok41 (by rfl) (by rfl))⟩,
  ⟨2038, .positive (stress1Chunk_sound StressBatch0.ok13 2038 (by decide))⟩,
  ⟨2039, .positive (stress1Chunk_sound StressBatch0.ok13 2039 (by decide))⟩,
  ⟨2040, .support (SupportBatch6.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨2041, .support (SupportBatch6.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨2042, .support (SupportBatch6.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨2043, .support (SupportBatch6.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok42 (by rfl) (by rfl))⟩,
  ⟨2044, .support (SupportBatch6.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨2045, .support (SupportBatch6.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨2046, .support (SupportBatch6.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨2047, .support (SupportBatch6.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok43 (by rfl) (by rfl))⟩,
  ⟨2048, .support (SupportBatch6.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨2049, .support (SupportBatch6.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨2050, .support (SupportBatch6.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨2051, .support (SupportBatch6.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok44 (by rfl) (by rfl))⟩,
  ⟨2052, .support (SupportBatch6.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨2053, .support (SupportBatch6.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨2054, .support (SupportBatch6.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨2055, .support (SupportBatch6.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok45 (by rfl) (by rfl))⟩,
  ⟨2056, .support (SupportBatch6.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨2057, .support (SupportBatch6.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨2058, .support (SupportBatch6.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨2060, .support (SupportBatch6.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok46 (by rfl) (by rfl))⟩,
  ⟨2061, .support (SupportBatch6.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨2062, .support (SupportBatch6.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block24.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block24.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes24
