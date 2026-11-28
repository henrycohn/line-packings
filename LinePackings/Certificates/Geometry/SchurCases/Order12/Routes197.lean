module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block197
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch42
public import LinePackings.Certificates.Cases.Order12.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes197
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11691, .support (SupportBatch42.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok42 (by rfl) (by rfl))⟩,
  ⟨11692, .support (SupportBatch42.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok42 (by rfl) (by rfl))⟩,
  ⟨11693, .positive (stress1Chunk_sound StressBatch2.ok9 11693 (by decide))⟩,
  ⟨11694, .support (SupportBatch42.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok42 (by rfl) (by rfl))⟩,
  ⟨11695, .positive (stress1Chunk_sound StressBatch2.ok9 11695 (by decide))⟩,
  ⟨11696, .support (SupportBatch42.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok42 (by rfl) (by rfl))⟩,
  ⟨11697, .support (SupportBatch42.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok43 (by rfl) (by rfl))⟩,
  ⟨11698, .support (SupportBatch42.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok43 (by rfl) (by rfl))⟩,
  ⟨11699, .support (SupportBatch42.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok43 (by rfl) (by rfl))⟩,
  ⟨11700, .support (SupportBatch42.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok43 (by rfl) (by rfl))⟩,
  ⟨11701, .support (SupportBatch42.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok44 (by rfl) (by rfl))⟩,
  ⟨11702, .positive (stress1Chunk_sound StressBatch2.ok9 11702 (by decide))⟩,
  ⟨11703, .support (SupportBatch42.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok44 (by rfl) (by rfl))⟩,
  ⟨11704, .support (SupportBatch42.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok44 (by rfl) (by rfl))⟩,
  ⟨11705, .support (SupportBatch42.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok44 (by rfl) (by rfl))⟩,
  ⟨11706, .support (SupportBatch42.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok45 (by rfl) (by rfl))⟩,
  ⟨11707, .support (SupportBatch42.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok45 (by rfl) (by rfl))⟩,
  ⟨11708, .support (SupportBatch42.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok45 (by rfl) (by rfl))⟩,
  ⟨11709, .support (SupportBatch42.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok45 (by rfl) (by rfl))⟩,
  ⟨11710, .support (SupportBatch42.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok46 (by rfl) (by rfl))⟩,
  ⟨11711, .support (SupportBatch42.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok46 (by rfl) (by rfl))⟩,
  ⟨11712, .support (SupportBatch42.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok46 (by rfl) (by rfl))⟩,
  ⟨11713, .positive (stress1Chunk_sound StressBatch2.ok9 11713 (by decide))⟩,
  ⟨11715, .positive (stress1Chunk_sound StressBatch2.ok9 11715 (by decide))⟩,
  ⟨11716, .support (SupportBatch42.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok47 (by rfl) (by rfl))⟩,
  ⟨11717, .support (SupportBatch42.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok47 (by rfl) (by rfl))⟩,
  ⟨11718, .support (SupportBatch42.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok47 (by rfl) (by rfl))⟩,
  ⟨11719, .support (SupportBatch42.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok47 (by rfl) (by rfl))⟩,
  ⟨11720, .support (SupportBatch42.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok48 (by rfl) (by rfl))⟩,
  ⟨11721, .support (SupportBatch42.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok48 (by rfl) (by rfl))⟩,
  ⟨11722, .support (SupportBatch42.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok48 (by rfl) (by rfl))⟩,
  ⟨11723, .support (SupportBatch42.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok48 (by rfl) (by rfl))⟩,
  ⟨11725, .support (SupportBatch42.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok49 (by rfl) (by rfl))⟩,
  ⟨11726, .support (SupportBatch42.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok49 (by rfl) (by rfl))⟩,
  ⟨11727, .support (SupportBatch42.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok49 (by rfl) (by rfl))⟩,
  ⟨11728, .support (SupportBatch42.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok49 (by rfl) (by rfl))⟩,
  ⟨11729, .support (SupportBatch43.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok0 (by rfl) (by rfl))⟩,
  ⟨11730, .support (SupportBatch43.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok0 (by rfl) (by rfl))⟩,
  ⟨11731, .support (SupportBatch43.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok0 (by rfl) (by rfl))⟩,
  ⟨11732, .support (SupportBatch43.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok0 (by rfl) (by rfl))⟩,
  ⟨11733, .support (SupportBatch43.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok1 (by rfl) (by rfl))⟩,
  ⟨11734, .support (SupportBatch43.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block197.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block197.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes197
