module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block202
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch57

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes202
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨36248, .support (SupportBatch57.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok10 (by rfl) (by rfl))⟩,
  ⟨36270, .support (SupportBatch57.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok11 (by rfl) (by rfl))⟩,
  ⟨36296, .support (SupportBatch57.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok12 (by rfl) (by rfl))⟩,
  ⟨36297, .support (SupportBatch57.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok12 (by rfl) (by rfl))⟩,
  ⟨36307, .support (SupportBatch57.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok12 (by rfl) (by rfl))⟩,
  ⟨36361, .support (SupportBatch57.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok13 (by rfl) (by rfl))⟩,
  ⟨36434, .support (SupportBatch57.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok13 (by rfl) (by rfl))⟩,
  ⟨36491, .positive (stress1Chunk_sound StressBatch2.ok6 36491 (by decide))⟩,
  ⟨36493, .positive (stress1Chunk_sound StressBatch2.ok6 36493 (by decide))⟩,
  ⟨36494, .positive (stress1Chunk_sound StressBatch2.ok6 36494 (by decide))⟩,
  ⟨36495, .support (SupportBatch57.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok14 (by rfl) (by rfl))⟩,
  ⟨36496, .support (SupportBatch57.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok14 (by rfl) (by rfl))⟩,
  ⟨36500, .support (SupportBatch57.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok15 (by rfl) (by rfl))⟩,
  ⟨36501, .positive (stress1Chunk_sound StressBatch2.ok6 36501 (by decide))⟩,
  ⟨36502, .positive (stress1Chunk_sound StressBatch2.ok6 36502 (by decide))⟩,
  ⟨36503, .positive (stress1Chunk_sound StressBatch2.ok6 36503 (by decide))⟩,
  ⟨36504, .support (SupportBatch57.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok15 (by rfl) (by rfl))⟩,
  ⟨36505, .positive (stress1Chunk_sound StressBatch2.ok6 36505 (by decide))⟩,
  ⟨36506, .support (SupportBatch57.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok15 (by rfl) (by rfl))⟩,
  ⟨36508, .support (SupportBatch57.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok16 (by rfl) (by rfl))⟩,
  ⟨36509, .support (SupportBatch57.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok16 (by rfl) (by rfl))⟩,
  ⟨36512, .support (SupportBatch57.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok16 (by rfl) (by rfl))⟩,
  ⟨36513, .support (SupportBatch57.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok17 (by rfl) (by rfl))⟩,
  ⟨36514, .support (SupportBatch57.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok17 (by rfl) (by rfl))⟩,
  ⟨36518, .support (SupportBatch57.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok17 (by rfl) (by rfl))⟩,
  ⟨36520, .support (SupportBatch57.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok18 (by rfl) (by rfl))⟩,
  ⟨36521, .support (SupportBatch57.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok18 (by rfl) (by rfl))⟩,
  ⟨36524, .support (SupportBatch57.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok18 (by rfl) (by rfl))⟩,
  ⟨36525, .support (SupportBatch57.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok18 (by rfl) (by rfl))⟩,
  ⟨36526, .support (SupportBatch57.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok19 (by rfl) (by rfl))⟩,
  ⟨36531, .support (SupportBatch57.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok19 (by rfl) (by rfl))⟩,
  ⟨36532, .support (SupportBatch57.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok19 (by rfl) (by rfl))⟩,
  ⟨36533, .support (SupportBatch57.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok20 (by rfl) (by rfl))⟩,
  ⟨36534, .support (SupportBatch57.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok20 (by rfl) (by rfl))⟩,
  ⟨36535, .positive (stress1Chunk_sound StressBatch2.ok6 36535 (by decide))⟩,
  ⟨36536, .support (SupportBatch57.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok20 (by rfl) (by rfl))⟩,
  ⟨36537, .support (SupportBatch57.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok20 (by rfl) (by rfl))⟩,
  ⟨36539, .support (SupportBatch57.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok21 (by rfl) (by rfl))⟩,
  ⟨36542, .positive (stress1Chunk_sound StressBatch2.ok6 36542 (by decide))⟩,
  ⟨36543, .positive (stress1Chunk_sound StressBatch2.ok6 36543 (by decide))⟩,
  ⟨36544, .support (SupportBatch57.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok22 (by rfl) (by rfl))⟩,
  ⟨36546, .positive (stress1Chunk_sound StressBatch2.ok6 36546 (by decide))⟩,
  ⟨36548, .positive (stress1Chunk_sound StressBatch2.ok6 36548 (by decide))⟩,
  ⟨36550, .support (SupportBatch57.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok22 (by rfl) (by rfl))⟩,
  ⟨36551, .support (SupportBatch57.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok23 (by rfl) (by rfl))⟩,
  ⟨36552, .support (SupportBatch57.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok23 (by rfl) (by rfl))⟩,
  ⟨36553, .support (SupportBatch57.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok23 (by rfl) (by rfl))⟩,
  ⟨36554, .support (SupportBatch57.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok23 (by rfl) (by rfl))⟩,
  ⟨36558, .support (SupportBatch57.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok24 (by rfl) (by rfl))⟩,
  ⟨36559, .support (SupportBatch57.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok24 (by rfl) (by rfl))⟩,
  ⟨36560, .support (SupportBatch57.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok24 (by rfl) (by rfl))⟩,
  ⟨36561, .support (SupportBatch57.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok25 (by rfl) (by rfl))⟩,
  ⟨36564, .support (SupportBatch57.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok25 (by rfl) (by rfl))⟩,
  ⟨36566, .support (SupportBatch57.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok25 (by rfl) (by rfl))⟩,
  ⟨36567, .support (SupportBatch57.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok25 (by rfl) (by rfl))⟩,
  ⟨36569, .support (SupportBatch57.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok26 (by rfl) (by rfl))⟩,
  ⟨36570, .support (SupportBatch57.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok26 (by rfl) (by rfl))⟩,
  ⟨36577, .positive (stress1Chunk_sound StressBatch2.ok6 36577 (by decide))⟩,
  ⟨36578, .support (SupportBatch57.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok27 (by rfl) (by rfl))⟩,
  ⟨36579, .support (SupportBatch57.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok27 (by rfl) (by rfl))⟩,
  ⟨36580, .support (SupportBatch57.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok27 (by rfl) (by rfl))⟩,
  ⟨36581, .support (SupportBatch57.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok28 (by rfl) (by rfl))⟩,
  ⟨36583, .support (SupportBatch57.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok28 (by rfl) (by rfl))⟩,
  ⟨36584, .support (SupportBatch57.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok28 (by rfl) (by rfl))⟩,
  ⟨36590, .support (SupportBatch57.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok30 (by rfl) (by rfl))⟩,
  ⟨36591, .support (SupportBatch57.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok30 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block202.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block202.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes202
