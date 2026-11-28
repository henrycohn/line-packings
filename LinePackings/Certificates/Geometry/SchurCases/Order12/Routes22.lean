module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block22
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes22
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1905, .support (SupportBatch6.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨1906, .support (SupportBatch6.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨1907, .support (SupportBatch6.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok10 (by rfl) (by rfl))⟩,
  ⟨1908, .support (SupportBatch6.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨1909, .support (SupportBatch6.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨1910, .support (SupportBatch6.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨1911, .support (SupportBatch6.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok11 (by rfl) (by rfl))⟩,
  ⟨1912, .support (SupportBatch6.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨1913, .support (SupportBatch6.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨1914, .support (SupportBatch6.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨1915, .support (SupportBatch6.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok12 (by rfl) (by rfl))⟩,
  ⟨1916, .support (SupportBatch6.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨1917, .support (SupportBatch6.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨1918, .support (SupportBatch6.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨1919, .support (SupportBatch6.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok13 (by rfl) (by rfl))⟩,
  ⟨1920, .support (SupportBatch6.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨1921, .support (SupportBatch6.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨1922, .support (SupportBatch6.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨1923, .support (SupportBatch6.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok14 (by rfl) (by rfl))⟩,
  ⟨1924, .support (SupportBatch6.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨1925, .support (SupportBatch6.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨1926, .support (SupportBatch6.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨1927, .support (SupportBatch6.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok15 (by rfl) (by rfl))⟩,
  ⟨1928, .support (SupportBatch6.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨1929, .support (SupportBatch6.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨1930, .support (SupportBatch6.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨1931, .support (SupportBatch6.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok16 (by rfl) (by rfl))⟩,
  ⟨1932, .support (SupportBatch6.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨1933, .support (SupportBatch6.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨1934, .support (SupportBatch6.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨1935, .support (SupportBatch6.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok17 (by rfl) (by rfl))⟩,
  ⟨1936, .support (SupportBatch6.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨1937, .support (SupportBatch6.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨1938, .support (SupportBatch6.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨1939, .support (SupportBatch6.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok18 (by rfl) (by rfl))⟩,
  ⟨1940, .support (SupportBatch6.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨1941, .support (SupportBatch6.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨1942, .support (SupportBatch6.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨1943, .support (SupportBatch6.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok19 (by rfl) (by rfl))⟩,
  ⟨1944, .support (SupportBatch6.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨1945, .support (SupportBatch6.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨1946, .support (SupportBatch6.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨1947, .support (SupportBatch6.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok20 (by rfl) (by rfl))⟩,
  ⟨1948, .support (SupportBatch6.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨1949, .support (SupportBatch6.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨1950, .support (SupportBatch6.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨1951, .support (SupportBatch6.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok21 (by rfl) (by rfl))⟩,
  ⟨1952, .support (SupportBatch6.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨1953, .support (SupportBatch6.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨1954, .support (SupportBatch6.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨1955, .support (SupportBatch6.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok22 (by rfl) (by rfl))⟩,
  ⟨1956, .support (SupportBatch6.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨1957, .support (SupportBatch6.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok23 (by rfl) (by rfl))⟩,
  ⟨1958, .support (SupportBatch6.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block22.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block22.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes22
