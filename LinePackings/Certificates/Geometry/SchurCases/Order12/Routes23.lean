module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block23
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes23
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1959, .support (SupportBatch6.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨1960, .support (SupportBatch6.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨1961, .support (SupportBatch6.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨1962, .support (SupportBatch6.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨1964, .support (SupportBatch6.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok24 (by rfl) (by rfl))⟩,
  ⟨1965, .support (SupportBatch6.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨1966, .support (SupportBatch6.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨1967, .support (SupportBatch6.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨1968, .support (SupportBatch6.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok25 (by rfl) (by rfl))⟩,
  ⟨1969, .support (SupportBatch6.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨1970, .positive (stress1Chunk_sound StressBatch0.ok13 1970 (by decide))⟩,
  ⟨1971, .support (SupportBatch6.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨1972, .support (SupportBatch6.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨1973, .support (SupportBatch6.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok26 (by rfl) (by rfl))⟩,
  ⟨1974, .support (SupportBatch6.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨1975, .support (SupportBatch6.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨1976, .support (SupportBatch6.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨1977, .support (SupportBatch6.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok27 (by rfl) (by rfl))⟩,
  ⟨1978, .support (SupportBatch6.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨1979, .support (SupportBatch6.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨1980, .support (SupportBatch6.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨1981, .support (SupportBatch6.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok28 (by rfl) (by rfl))⟩,
  ⟨1982, .support (SupportBatch6.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨1983, .support (SupportBatch6.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨1984, .support (SupportBatch6.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨1985, .support (SupportBatch6.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok29 (by rfl) (by rfl))⟩,
  ⟨1986, .support (SupportBatch6.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨1987, .support (SupportBatch6.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨1988, .support (SupportBatch6.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨1989, .support (SupportBatch6.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok30 (by rfl) (by rfl))⟩,
  ⟨1990, .support (SupportBatch6.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨1991, .support (SupportBatch6.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨1992, .support (SupportBatch6.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨1993, .support (SupportBatch6.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok31 (by rfl) (by rfl))⟩,
  ⟨1994, .support (SupportBatch6.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨1995, .support (SupportBatch6.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨1996, .support (SupportBatch6.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨1997, .support (SupportBatch6.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok32 (by rfl) (by rfl))⟩,
  ⟨1998, .support (SupportBatch6.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨1999, .support (SupportBatch6.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨2000, .support (SupportBatch6.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨2001, .support (SupportBatch6.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok33 (by rfl) (by rfl))⟩,
  ⟨2002, .support (SupportBatch6.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨2003, .support (SupportBatch6.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨2004, .support (SupportBatch6.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨2005, .support (SupportBatch6.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok34 (by rfl) (by rfl))⟩,
  ⟨2006, .support (SupportBatch6.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨2007, .support (SupportBatch6.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨2008, .support (SupportBatch6.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨2009, .support (SupportBatch6.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok35 (by rfl) (by rfl))⟩,
  ⟨2010, .support (SupportBatch6.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok36 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block23.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block23.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes23
