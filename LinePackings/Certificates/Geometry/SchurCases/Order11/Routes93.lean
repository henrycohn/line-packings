module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block93
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch30

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes93
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨14596, .support (SupportBatch30.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok11 (by rfl) (by rfl))⟩,
  ⟨14603, .positive (stress1Chunk_sound StressBatch2.ok2 14603 (by decide))⟩,
  ⟨14604, .positive (stress1Chunk_sound StressBatch2.ok2 14604 (by decide))⟩,
  ⟨14605, .support (SupportBatch30.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok11 (by rfl) (by rfl))⟩,
  ⟨14606, .positive (stress1Chunk_sound StressBatch2.ok2 14606 (by decide))⟩,
  ⟨14607, .support (SupportBatch30.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok11 (by rfl) (by rfl))⟩,
  ⟨14608, .support (SupportBatch30.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok11 (by rfl) (by rfl))⟩,
  ⟨14609, .support (SupportBatch30.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok12 (by rfl) (by rfl))⟩,
  ⟨14610, .support (SupportBatch30.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok12 (by rfl) (by rfl))⟩,
  ⟨14611, .support (SupportBatch30.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok12 (by rfl) (by rfl))⟩,
  ⟨14612, .support (SupportBatch30.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok12 (by rfl) (by rfl))⟩,
  ⟨14613, .support (SupportBatch30.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok13 (by rfl) (by rfl))⟩,
  ⟨14614, .support (SupportBatch30.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok13 (by rfl) (by rfl))⟩,
  ⟨14615, .support (SupportBatch30.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok13 (by rfl) (by rfl))⟩,
  ⟨14616, .support (SupportBatch30.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok13 (by rfl) (by rfl))⟩,
  ⟨14617, .positive (stress1Chunk_sound StressBatch2.ok2 14617 (by decide))⟩,
  ⟨14618, .support (SupportBatch30.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok14 (by rfl) (by rfl))⟩,
  ⟨14619, .support (SupportBatch30.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok14 (by rfl) (by rfl))⟩,
  ⟨14620, .support (SupportBatch30.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok14 (by rfl) (by rfl))⟩,
  ⟨14621, .support (SupportBatch30.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok14 (by rfl) (by rfl))⟩,
  ⟨14622, .positive (stress1Chunk_sound StressBatch2.ok2 14622 (by decide))⟩,
  ⟨14623, .support (SupportBatch30.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok15 (by rfl) (by rfl))⟩,
  ⟨14624, .support (SupportBatch30.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok15 (by rfl) (by rfl))⟩,
  ⟨14625, .support (SupportBatch30.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok15 (by rfl) (by rfl))⟩,
  ⟨14626, .support (SupportBatch30.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok15 (by rfl) (by rfl))⟩,
  ⟨14627, .support (SupportBatch30.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok16 (by rfl) (by rfl))⟩,
  ⟨14628, .support (SupportBatch30.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok16 (by rfl) (by rfl))⟩,
  ⟨14630, .support (SupportBatch30.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok16 (by rfl) (by rfl))⟩,
  ⟨14631, .support (SupportBatch30.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok16 (by rfl) (by rfl))⟩,
  ⟨14632, .support (SupportBatch30.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok17 (by rfl) (by rfl))⟩,
  ⟨14633, .support (SupportBatch30.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok17 (by rfl) (by rfl))⟩,
  ⟨14634, .support (SupportBatch30.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok17 (by rfl) (by rfl))⟩,
  ⟨14635, .support (SupportBatch30.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok17 (by rfl) (by rfl))⟩,
  ⟨14641, .support (SupportBatch30.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok18 (by rfl) (by rfl))⟩,
  ⟨14642, .support (SupportBatch30.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok18 (by rfl) (by rfl))⟩,
  ⟨14643, .support (SupportBatch30.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok18 (by rfl) (by rfl))⟩,
  ⟨14644, .support (SupportBatch30.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok19 (by rfl) (by rfl))⟩,
  ⟨14645, .support (SupportBatch30.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok19 (by rfl) (by rfl))⟩,
  ⟨14648, .support (SupportBatch30.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok19 (by rfl) (by rfl))⟩,
  ⟨14650, .support (SupportBatch30.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok19 (by rfl) (by rfl))⟩,
  ⟨14651, .support (SupportBatch30.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok20 (by rfl) (by rfl))⟩,
  ⟨14652, .support (SupportBatch30.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok20 (by rfl) (by rfl))⟩,
  ⟨14653, .positive (stress1Chunk_sound StressBatch2.ok3 14653 (by decide))⟩,
  ⟨14654, .positive (stress1Chunk_sound StressBatch2.ok3 14654 (by decide))⟩,
  ⟨14655, .support (SupportBatch30.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok20 (by rfl) (by rfl))⟩,
  ⟨14656, .support (SupportBatch30.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok20 (by rfl) (by rfl))⟩,
  ⟨14657, .support (SupportBatch30.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok21 (by rfl) (by rfl))⟩,
  ⟨14658, .support (SupportBatch30.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok21 (by rfl) (by rfl))⟩,
  ⟨14659, .support (SupportBatch30.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok21 (by rfl) (by rfl))⟩,
  ⟨14660, .support (SupportBatch30.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok21 (by rfl) (by rfl))⟩,
  ⟨14661, .support (SupportBatch30.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok22 (by rfl) (by rfl))⟩,
  ⟨14662, .support (SupportBatch30.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok22 (by rfl) (by rfl))⟩,
  ⟨14664, .support (SupportBatch30.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok22 (by rfl) (by rfl))⟩,
  ⟨14665, .support (SupportBatch30.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok22 (by rfl) (by rfl))⟩,
  ⟨14666, .positive (stress1Chunk_sound StressBatch2.ok3 14666 (by decide))⟩,
  ⟨14667, .positive (stress1Chunk_sound StressBatch2.ok3 14667 (by decide))⟩,
  ⟨14668, .support (SupportBatch30.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok23 (by rfl) (by rfl))⟩,
  ⟨14669, .support (SupportBatch30.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok23 (by rfl) (by rfl))⟩,
  ⟨14670, .support (SupportBatch30.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok23 (by rfl) (by rfl))⟩,
  ⟨14671, .support (SupportBatch30.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok23 (by rfl) (by rfl))⟩,
  ⟨14672, .support (SupportBatch30.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok24 (by rfl) (by rfl))⟩,
  ⟨14673, .support (SupportBatch30.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok24 (by rfl) (by rfl))⟩,
  ⟨14674, .support (SupportBatch30.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok24 (by rfl) (by rfl))⟩,
  ⟨14675, .positive (stress1Chunk_sound StressBatch2.ok3 14675 (by decide))⟩,
  ⟨14676, .support (SupportBatch30.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok24 (by rfl) (by rfl))⟩,
  ⟨14677, .positive (stress1Chunk_sound StressBatch2.ok3 14677 (by decide))⟩,
  ⟨14678, .support (SupportBatch30.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok25 (by rfl) (by rfl))⟩,
  ⟨14679, .support (SupportBatch30.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok25 (by rfl) (by rfl))⟩,
  ⟨14680, .support (SupportBatch30.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok25 (by rfl) (by rfl))⟩,
  ⟨14681, .support (SupportBatch30.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok25 (by rfl) (by rfl))⟩,
  ⟨14687, .positive (stress1Chunk_sound StressBatch2.ok3 14687 (by decide))⟩,
  ⟨14688, .support (SupportBatch30.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok26 (by rfl) (by rfl))⟩,
  ⟨14689, .support (SupportBatch30.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok26 (by rfl) (by rfl))⟩,
  ⟨14690, .support (SupportBatch30.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok26 (by rfl) (by rfl))⟩,
  ⟨14691, .support (SupportBatch30.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok26 (by rfl) (by rfl))⟩,
  ⟨14692, .support (SupportBatch30.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok27 (by rfl) (by rfl))⟩,
  ⟨14693, .positive (stress1Chunk_sound StressBatch2.ok3 14693 (by decide))⟩,
  ⟨14694, .support (SupportBatch30.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok27 (by rfl) (by rfl))⟩,
  ⟨14695, .support (SupportBatch30.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok27 (by rfl) (by rfl))⟩,
  ⟨14696, .support (SupportBatch30.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok27 (by rfl) (by rfl))⟩,
  ⟨14698, .support (SupportBatch30.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok28 (by rfl) (by rfl))⟩,
  ⟨14699, .support (SupportBatch30.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok28 (by rfl) (by rfl))⟩,
  ⟨14700, .support (SupportBatch30.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok28 (by rfl) (by rfl))⟩,
  ⟨14701, .support (SupportBatch30.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok28 (by rfl) (by rfl))⟩,
  ⟨14702, .support (SupportBatch30.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block93.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block93.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes93
