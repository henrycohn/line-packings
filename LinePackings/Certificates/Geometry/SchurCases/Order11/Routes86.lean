module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block86
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch28

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes86
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨13616, .support (SupportBatch28.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok7 (by rfl) (by rfl))⟩,
  ⟨13617, .support (SupportBatch28.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok7 (by rfl) (by rfl))⟩,
  ⟨13618, .positive (stress1Chunk_sound StressBatch2.ok1 13618 (by decide))⟩,
  ⟨13619, .support (SupportBatch28.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok7 (by rfl) (by rfl))⟩,
  ⟨13620, .support (SupportBatch28.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok7 (by rfl) (by rfl))⟩,
  ⟨13621, .support (SupportBatch28.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok8 (by rfl) (by rfl))⟩,
  ⟨13622, .support (SupportBatch28.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok8 (by rfl) (by rfl))⟩,
  ⟨13623, .support (SupportBatch28.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok8 (by rfl) (by rfl))⟩,
  ⟨13624, .support (SupportBatch28.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok8 (by rfl) (by rfl))⟩,
  ⟨13625, .support (SupportBatch28.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok9 (by rfl) (by rfl))⟩,
  ⟨13626, .support (SupportBatch28.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok9 (by rfl) (by rfl))⟩,
  ⟨13627, .support (SupportBatch28.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok9 (by rfl) (by rfl))⟩,
  ⟨13628, .support (SupportBatch28.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok9 (by rfl) (by rfl))⟩,
  ⟨13629, .support (SupportBatch28.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok10 (by rfl) (by rfl))⟩,
  ⟨13630, .support (SupportBatch28.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok10 (by rfl) (by rfl))⟩,
  ⟨13631, .support (SupportBatch28.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok10 (by rfl) (by rfl))⟩,
  ⟨13632, .support (SupportBatch28.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok10 (by rfl) (by rfl))⟩,
  ⟨13633, .support (SupportBatch28.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok11 (by rfl) (by rfl))⟩,
  ⟨13634, .support (SupportBatch28.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok11 (by rfl) (by rfl))⟩,
  ⟨13635, .support (SupportBatch28.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok11 (by rfl) (by rfl))⟩,
  ⟨13636, .support (SupportBatch28.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok11 (by rfl) (by rfl))⟩,
  ⟨13638, .support (SupportBatch28.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok12 (by rfl) (by rfl))⟩,
  ⟨13639, .support (SupportBatch28.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok12 (by rfl) (by rfl))⟩,
  ⟨13640, .support (SupportBatch28.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok12 (by rfl) (by rfl))⟩,
  ⟨13641, .support (SupportBatch28.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok12 (by rfl) (by rfl))⟩,
  ⟨13642, .support (SupportBatch28.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok13 (by rfl) (by rfl))⟩,
  ⟨13643, .support (SupportBatch28.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok13 (by rfl) (by rfl))⟩,
  ⟨13644, .support (SupportBatch28.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok13 (by rfl) (by rfl))⟩,
  ⟨13646, .support (SupportBatch28.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok13 (by rfl) (by rfl))⟩,
  ⟨13647, .support (SupportBatch28.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok14 (by rfl) (by rfl))⟩,
  ⟨13648, .support (SupportBatch28.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok14 (by rfl) (by rfl))⟩,
  ⟨13649, .support (SupportBatch28.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok14 (by rfl) (by rfl))⟩,
  ⟨13650, .support (SupportBatch28.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok14 (by rfl) (by rfl))⟩,
  ⟨13652, .support (SupportBatch28.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok15 (by rfl) (by rfl))⟩,
  ⟨13653, .support (SupportBatch28.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok15 (by rfl) (by rfl))⟩,
  ⟨13654, .support (SupportBatch28.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok15 (by rfl) (by rfl))⟩,
  ⟨13655, .support (SupportBatch28.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok15 (by rfl) (by rfl))⟩,
  ⟨13656, .support (SupportBatch28.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok16 (by rfl) (by rfl))⟩,
  ⟨13657, .support (SupportBatch28.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok16 (by rfl) (by rfl))⟩,
  ⟨13658, .support (SupportBatch28.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok16 (by rfl) (by rfl))⟩,
  ⟨13659, .support (SupportBatch28.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok16 (by rfl) (by rfl))⟩,
  ⟨13660, .support (SupportBatch28.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok17 (by rfl) (by rfl))⟩,
  ⟨13662, .support (SupportBatch28.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok17 (by rfl) (by rfl))⟩,
  ⟨13663, .support (SupportBatch28.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok17 (by rfl) (by rfl))⟩,
  ⟨13665, .support (SupportBatch28.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok17 (by rfl) (by rfl))⟩,
  ⟨13666, .support (SupportBatch28.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok18 (by rfl) (by rfl))⟩,
  ⟨13667, .support (SupportBatch28.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok18 (by rfl) (by rfl))⟩,
  ⟨13669, .support (SupportBatch28.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok18 (by rfl) (by rfl))⟩,
  ⟨13670, .support (SupportBatch28.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok18 (by rfl) (by rfl))⟩,
  ⟨13671, .support (SupportBatch28.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok19 (by rfl) (by rfl))⟩,
  ⟨13672, .support (SupportBatch28.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok19 (by rfl) (by rfl))⟩,
  ⟨13673, .support (SupportBatch28.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok19 (by rfl) (by rfl))⟩,
  ⟨13674, .support (SupportBatch28.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok19 (by rfl) (by rfl))⟩,
  ⟨13675, .support (SupportBatch28.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok20 (by rfl) (by rfl))⟩,
  ⟨13677, .support (SupportBatch28.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok20 (by rfl) (by rfl))⟩,
  ⟨13678, .positive (stress1Chunk_sound StressBatch2.ok1 13678 (by decide))⟩,
  ⟨13679, .support (SupportBatch28.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok20 (by rfl) (by rfl))⟩,
  ⟨13681, .support (SupportBatch28.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok20 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block86.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block86.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes86
