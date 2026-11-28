module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block99
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes99
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15423, .support (SupportBatch32.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok13 (by rfl) (by rfl))⟩,
  ⟨15425, .support (SupportBatch32.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok13 (by rfl) (by rfl))⟩,
  ⟨15426, .support (SupportBatch32.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok13 (by rfl) (by rfl))⟩,
  ⟨15428, .support (SupportBatch32.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok14 (by rfl) (by rfl))⟩,
  ⟨15429, .support (SupportBatch32.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok14 (by rfl) (by rfl))⟩,
  ⟨15430, .support (SupportBatch32.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok14 (by rfl) (by rfl))⟩,
  ⟨15432, .support (SupportBatch32.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok14 (by rfl) (by rfl))⟩,
  ⟨15433, .support (SupportBatch32.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok15 (by rfl) (by rfl))⟩,
  ⟨15434, .support (SupportBatch32.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok15 (by rfl) (by rfl))⟩,
  ⟨15435, .support (SupportBatch32.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok15 (by rfl) (by rfl))⟩,
  ⟨15436, .support (SupportBatch32.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok15 (by rfl) (by rfl))⟩,
  ⟨15437, .support (SupportBatch32.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok16 (by rfl) (by rfl))⟩,
  ⟨15438, .support (SupportBatch32.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok16 (by rfl) (by rfl))⟩,
  ⟨15439, .support (SupportBatch32.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok16 (by rfl) (by rfl))⟩,
  ⟨15441, .support (SupportBatch32.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok17 (by rfl) (by rfl))⟩,
  ⟨15442, .support (SupportBatch32.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok17 (by rfl) (by rfl))⟩,
  ⟨15443, .support (SupportBatch32.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok17 (by rfl) (by rfl))⟩,
  ⟨15444, .support (SupportBatch32.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok17 (by rfl) (by rfl))⟩,
  ⟨15445, .support (SupportBatch32.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok18 (by rfl) (by rfl))⟩,
  ⟨15446, .support (SupportBatch32.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok18 (by rfl) (by rfl))⟩,
  ⟨15447, .support (SupportBatch32.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok18 (by rfl) (by rfl))⟩,
  ⟨15448, .support (SupportBatch32.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok18 (by rfl) (by rfl))⟩,
  ⟨15450, .support (SupportBatch32.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok19 (by rfl) (by rfl))⟩,
  ⟨15451, .support (SupportBatch32.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok19 (by rfl) (by rfl))⟩,
  ⟨15452, .support (SupportBatch32.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok19 (by rfl) (by rfl))⟩,
  ⟨15457, .support (SupportBatch32.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok19 (by rfl) (by rfl))⟩,
  ⟨15458, .support (SupportBatch32.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok20 (by rfl) (by rfl))⟩,
  ⟨15459, .support (SupportBatch32.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok20 (by rfl) (by rfl))⟩,
  ⟨15460, .support (SupportBatch32.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok20 (by rfl) (by rfl))⟩,
  ⟨15461, .support (SupportBatch32.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok20 (by rfl) (by rfl))⟩,
  ⟨15463, .support (SupportBatch32.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok21 (by rfl) (by rfl))⟩,
  ⟨15464, .support (SupportBatch32.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok21 (by rfl) (by rfl))⟩,
  ⟨15465, .support (SupportBatch32.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok21 (by rfl) (by rfl))⟩,
  ⟨15466, .support (SupportBatch32.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok21 (by rfl) (by rfl))⟩,
  ⟨15467, .support (SupportBatch32.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok22 (by rfl) (by rfl))⟩,
  ⟨15468, .support (SupportBatch32.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok22 (by rfl) (by rfl))⟩,
  ⟨15469, .support (SupportBatch32.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok22 (by rfl) (by rfl))⟩,
  ⟨15471, .support (SupportBatch32.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok22 (by rfl) (by rfl))⟩,
  ⟨15472, .support (SupportBatch32.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok23 (by rfl) (by rfl))⟩,
  ⟨15473, .support (SupportBatch32.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok23 (by rfl) (by rfl))⟩,
  ⟨15474, .support (SupportBatch32.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok23 (by rfl) (by rfl))⟩,
  ⟨15475, .support (SupportBatch32.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok23 (by rfl) (by rfl))⟩,
  ⟨15476, .support (SupportBatch32.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok24 (by rfl) (by rfl))⟩,
  ⟨15477, .support (SupportBatch32.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok24 (by rfl) (by rfl))⟩,
  ⟨15479, .support (SupportBatch32.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok24 (by rfl) (by rfl))⟩,
  ⟨15480, .support (SupportBatch32.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok24 (by rfl) (by rfl))⟩,
  ⟨15482, .support (SupportBatch32.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block99.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block99.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes99
