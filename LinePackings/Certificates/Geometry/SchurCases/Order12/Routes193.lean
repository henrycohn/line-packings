module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block193
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch41
public import LinePackings.Certificates.Cases.Order12.SupportBatch42

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes193
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11456, .support (SupportBatch41.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok43 (by rfl) (by rfl))⟩,
  ⟨11457, .positive (stress1Chunk_sound StressBatch2.ok8 11457 (by decide))⟩,
  ⟨11458, .support (SupportBatch41.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok43 (by rfl) (by rfl))⟩,
  ⟨11459, .support (SupportBatch41.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok44 (by rfl) (by rfl))⟩,
  ⟨11461, .support (SupportBatch41.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok44 (by rfl) (by rfl))⟩,
  ⟨11462, .support (SupportBatch41.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok44 (by rfl) (by rfl))⟩,
  ⟨11463, .support (SupportBatch41.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok44 (by rfl) (by rfl))⟩,
  ⟨11464, .support (SupportBatch41.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok45 (by rfl) (by rfl))⟩,
  ⟨11465, .support (SupportBatch41.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok45 (by rfl) (by rfl))⟩,
  ⟨11466, .support (SupportBatch41.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok45 (by rfl) (by rfl))⟩,
  ⟨11467, .support (SupportBatch41.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok45 (by rfl) (by rfl))⟩,
  ⟨11468, .support (SupportBatch41.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok46 (by rfl) (by rfl))⟩,
  ⟨11469, .support (SupportBatch41.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok46 (by rfl) (by rfl))⟩,
  ⟨11470, .support (SupportBatch41.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok46 (by rfl) (by rfl))⟩,
  ⟨11471, .support (SupportBatch41.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok46 (by rfl) (by rfl))⟩,
  ⟨11472, .support (SupportBatch41.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok47 (by rfl) (by rfl))⟩,
  ⟨11473, .support (SupportBatch41.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok47 (by rfl) (by rfl))⟩,
  ⟨11474, .support (SupportBatch41.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok47 (by rfl) (by rfl))⟩,
  ⟨11477, .support (SupportBatch41.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok47 (by rfl) (by rfl))⟩,
  ⟨11478, .support (SupportBatch41.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok48 (by rfl) (by rfl))⟩,
  ⟨11479, .support (SupportBatch41.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok48 (by rfl) (by rfl))⟩,
  ⟨11480, .support (SupportBatch41.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok48 (by rfl) (by rfl))⟩,
  ⟨11481, .support (SupportBatch41.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok48 (by rfl) (by rfl))⟩,
  ⟨11482, .support (SupportBatch41.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok49 (by rfl) (by rfl))⟩,
  ⟨11484, .positive (stress1Chunk_sound StressBatch2.ok8 11484 (by decide))⟩,
  ⟨11485, .support (SupportBatch41.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok49 (by rfl) (by rfl))⟩,
  ⟨11486, .support (SupportBatch41.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok49 (by rfl) (by rfl))⟩,
  ⟨11487, .positive (stress1Chunk_sound StressBatch2.ok8 11487 (by decide))⟩,
  ⟨11488, .support (SupportBatch41.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok49 (by rfl) (by rfl))⟩,
  ⟨11489, .support (SupportBatch42.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok0 (by rfl) (by rfl))⟩,
  ⟨11490, .support (SupportBatch42.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok0 (by rfl) (by rfl))⟩,
  ⟨11491, .support (SupportBatch42.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok0 (by rfl) (by rfl))⟩,
  ⟨11492, .support (SupportBatch42.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok0 (by rfl) (by rfl))⟩,
  ⟨11493, .support (SupportBatch42.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok1 (by rfl) (by rfl))⟩,
  ⟨11494, .support (SupportBatch42.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok1 (by rfl) (by rfl))⟩,
  ⟨11495, .support (SupportBatch42.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok1 (by rfl) (by rfl))⟩,
  ⟨11496, .support (SupportBatch42.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok1 (by rfl) (by rfl))⟩,
  ⟨11497, .support (SupportBatch42.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok2 (by rfl) (by rfl))⟩,
  ⟨11498, .support (SupportBatch42.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok2 (by rfl) (by rfl))⟩,
  ⟨11499, .support (SupportBatch42.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block193.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block193.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes193
