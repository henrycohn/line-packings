module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block215
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes215
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12483, .support (SupportBatch46.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok11 (by rfl) (by rfl))⟩,
  ⟨12484, .support (SupportBatch46.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok11 (by rfl) (by rfl))⟩,
  ⟨12485, .support (SupportBatch46.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok11 (by rfl) (by rfl))⟩,
  ⟨12486, .support (SupportBatch46.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok12 (by rfl) (by rfl))⟩,
  ⟨12487, .support (SupportBatch46.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok12 (by rfl) (by rfl))⟩,
  ⟨12488, .support (SupportBatch46.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok12 (by rfl) (by rfl))⟩,
  ⟨12489, .support (SupportBatch46.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok12 (by rfl) (by rfl))⟩,
  ⟨12490, .support (SupportBatch46.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok13 (by rfl) (by rfl))⟩,
  ⟨12491, .support (SupportBatch46.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok13 (by rfl) (by rfl))⟩,
  ⟨12492, .support (SupportBatch46.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok13 (by rfl) (by rfl))⟩,
  ⟨12493, .support (SupportBatch46.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok13 (by rfl) (by rfl))⟩,
  ⟨12494, .support (SupportBatch46.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok14 (by rfl) (by rfl))⟩,
  ⟨12496, .support (SupportBatch46.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok14 (by rfl) (by rfl))⟩,
  ⟨12497, .support (SupportBatch46.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok14 (by rfl) (by rfl))⟩,
  ⟨12498, .support (SupportBatch46.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok14 (by rfl) (by rfl))⟩,
  ⟨12499, .support (SupportBatch46.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok15 (by rfl) (by rfl))⟩,
  ⟨12500, .support (SupportBatch46.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok15 (by rfl) (by rfl))⟩,
  ⟨12501, .support (SupportBatch46.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok15 (by rfl) (by rfl))⟩,
  ⟨12502, .support (SupportBatch46.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok15 (by rfl) (by rfl))⟩,
  ⟨12504, .support (SupportBatch46.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok16 (by rfl) (by rfl))⟩,
  ⟨12505, .support (SupportBatch46.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok16 (by rfl) (by rfl))⟩,
  ⟨12506, .support (SupportBatch46.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok16 (by rfl) (by rfl))⟩,
  ⟨12507, .support (SupportBatch46.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok16 (by rfl) (by rfl))⟩,
  ⟨12508, .support (SupportBatch46.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok17 (by rfl) (by rfl))⟩,
  ⟨12509, .support (SupportBatch46.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok17 (by rfl) (by rfl))⟩,
  ⟨12510, .support (SupportBatch46.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok17 (by rfl) (by rfl))⟩,
  ⟨12513, .support (SupportBatch46.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok17 (by rfl) (by rfl))⟩,
  ⟨12514, .support (SupportBatch46.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok18 (by rfl) (by rfl))⟩,
  ⟨12517, .support (SupportBatch46.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok18 (by rfl) (by rfl))⟩,
  ⟨12519, .support (SupportBatch46.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok18 (by rfl) (by rfl))⟩,
  ⟨12520, .support (SupportBatch46.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok18 (by rfl) (by rfl))⟩,
  ⟨12521, .support (SupportBatch46.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok19 (by rfl) (by rfl))⟩,
  ⟨12522, .support (SupportBatch46.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok19 (by rfl) (by rfl))⟩,
  ⟨12523, .support (SupportBatch46.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok19 (by rfl) (by rfl))⟩,
  ⟨12524, .support (SupportBatch46.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok19 (by rfl) (by rfl))⟩,
  ⟨12525, .support (SupportBatch46.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block215.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block215.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes215
