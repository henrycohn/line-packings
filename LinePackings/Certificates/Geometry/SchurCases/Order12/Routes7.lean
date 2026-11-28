module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block7
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes7
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨574, .support (SupportBatch2.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok7 (by rfl) (by rfl))⟩,
  ⟨575, .support (SupportBatch2.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok7 (by rfl) (by rfl))⟩,
  ⟨576, .support (SupportBatch2.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok8 (by rfl) (by rfl))⟩,
  ⟨577, .support (SupportBatch2.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok8 (by rfl) (by rfl))⟩,
  ⟨578, .support (SupportBatch2.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok8 (by rfl) (by rfl))⟩,
  ⟨579, .support (SupportBatch2.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok8 (by rfl) (by rfl))⟩,
  ⟨580, .support (SupportBatch2.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok9 (by rfl) (by rfl))⟩,
  ⟨581, .support (SupportBatch2.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok9 (by rfl) (by rfl))⟩,
  ⟨582, .support (SupportBatch2.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok9 (by rfl) (by rfl))⟩,
  ⟨583, .support (SupportBatch2.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok9 (by rfl) (by rfl))⟩,
  ⟨584, .support (SupportBatch2.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok10 (by rfl) (by rfl))⟩,
  ⟨585, .support (SupportBatch2.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok10 (by rfl) (by rfl))⟩,
  ⟨586, .support (SupportBatch2.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok10 (by rfl) (by rfl))⟩,
  ⟨587, .support (SupportBatch2.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok10 (by rfl) (by rfl))⟩,
  ⟨588, .support (SupportBatch2.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok11 (by rfl) (by rfl))⟩,
  ⟨589, .support (SupportBatch2.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok11 (by rfl) (by rfl))⟩,
  ⟨590, .support (SupportBatch2.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok11 (by rfl) (by rfl))⟩,
  ⟨592, .support (SupportBatch2.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok11 (by rfl) (by rfl))⟩,
  ⟨593, .support (SupportBatch2.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok12 (by rfl) (by rfl))⟩,
  ⟨594, .support (SupportBatch2.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok12 (by rfl) (by rfl))⟩,
  ⟨596, .support (SupportBatch2.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok12 (by rfl) (by rfl))⟩,
  ⟨597, .support (SupportBatch2.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok12 (by rfl) (by rfl))⟩,
  ⟨598, .support (SupportBatch2.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok13 (by rfl) (by rfl))⟩,
  ⟨599, .support (SupportBatch2.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok13 (by rfl) (by rfl))⟩,
  ⟨600, .support (SupportBatch2.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok13 (by rfl) (by rfl))⟩,
  ⟨601, .support (SupportBatch2.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok13 (by rfl) (by rfl))⟩,
  ⟨602, .support (SupportBatch2.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok14 (by rfl) (by rfl))⟩,
  ⟨603, .support (SupportBatch2.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok14 (by rfl) (by rfl))⟩,
  ⟨604, .support (SupportBatch2.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok14 (by rfl) (by rfl))⟩,
  ⟨605, .support (SupportBatch2.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok14 (by rfl) (by rfl))⟩,
  ⟨606, .support (SupportBatch2.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨607, .support (SupportBatch2.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨608, .positive (stress1Chunk_sound StressBatch0.ok5 608 (by decide))⟩,
  ⟨609, .support (SupportBatch2.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨610, .positive (stress1Chunk_sound StressBatch0.ok5 610 (by decide))⟩,
  ⟨611, .support (SupportBatch2.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨612, .support (SupportBatch2.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨614, .support (SupportBatch2.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨615, .support (SupportBatch2.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨616, .support (SupportBatch2.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨617, .support (SupportBatch2.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨618, .support (SupportBatch2.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨619, .support (SupportBatch2.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨621, .support (SupportBatch2.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨622, .support (SupportBatch2.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨623, .support (SupportBatch2.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨624, .support (SupportBatch2.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨626, .support (SupportBatch2.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨627, .support (SupportBatch2.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨628, .support (SupportBatch2.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨629, .support (SupportBatch2.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨630, .support (SupportBatch2.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨632, .support (SupportBatch2.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨633, .support (SupportBatch2.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨634, .support (SupportBatch2.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨635, .support (SupportBatch2.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨637, .support (SupportBatch2.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨638, .support (SupportBatch2.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨639, .support (SupportBatch2.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨640, .support (SupportBatch2.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨642, .support (SupportBatch2.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block7.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block7.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes7
