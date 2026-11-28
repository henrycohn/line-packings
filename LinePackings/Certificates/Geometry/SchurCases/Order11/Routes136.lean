module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block136
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch41
public import LinePackings.Certificates.Cases.Order11.SupportBatch42

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes136
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨18695, .support (SupportBatch41.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok44 (by rfl) (by rfl))⟩,
  ⟨18698, .support (SupportBatch41.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok44 (by rfl) (by rfl))⟩,
  ⟨18702, .support (SupportBatch41.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok45 (by rfl) (by rfl))⟩,
  ⟨18704, .support (SupportBatch41.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok45 (by rfl) (by rfl))⟩,
  ⟨18706, .support (SupportBatch41.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok45 (by rfl) (by rfl))⟩,
  ⟨18712, .support (SupportBatch41.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok45 (by rfl) (by rfl))⟩,
  ⟨18723, .support (SupportBatch41.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok46 (by rfl) (by rfl))⟩,
  ⟨18725, .support (SupportBatch41.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok46 (by rfl) (by rfl))⟩,
  ⟨18727, .support (SupportBatch41.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok46 (by rfl) (by rfl))⟩,
  ⟨18729, .support (SupportBatch41.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok46 (by rfl) (by rfl))⟩,
  ⟨18732, .support (SupportBatch41.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok47 (by rfl) (by rfl))⟩,
  ⟨18741, .support (SupportBatch41.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok47 (by rfl) (by rfl))⟩,
  ⟨18742, .support (SupportBatch41.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok47 (by rfl) (by rfl))⟩,
  ⟨18750, .support (SupportBatch41.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok47 (by rfl) (by rfl))⟩,
  ⟨18752, .support (SupportBatch41.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok48 (by rfl) (by rfl))⟩,
  ⟨18753, .support (SupportBatch41.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok48 (by rfl) (by rfl))⟩,
  ⟨18755, .support (SupportBatch41.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok48 (by rfl) (by rfl))⟩,
  ⟨18757, .support (SupportBatch41.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok48 (by rfl) (by rfl))⟩,
  ⟨18760, .support (SupportBatch41.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok49 (by rfl) (by rfl))⟩,
  ⟨18762, .support (SupportBatch41.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok49 (by rfl) (by rfl))⟩,
  ⟨18763, .support (SupportBatch41.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok49 (by rfl) (by rfl))⟩,
  ⟨18771, .support (SupportBatch41.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok49 (by rfl) (by rfl))⟩,
  ⟨18773, .support (SupportBatch42.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok0 (by rfl) (by rfl))⟩,
  ⟨18785, .support (SupportBatch42.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok0 (by rfl) (by rfl))⟩,
  ⟨18787, .support (SupportBatch42.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok0 (by rfl) (by rfl))⟩,
  ⟨18797, .support (SupportBatch42.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok0 (by rfl) (by rfl))⟩,
  ⟨18798, .support (SupportBatch42.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok1 (by rfl) (by rfl))⟩,
  ⟨18799, .support (SupportBatch42.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok1 (by rfl) (by rfl))⟩,
  ⟨18803, .support (SupportBatch42.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok1 (by rfl) (by rfl))⟩,
  ⟨18804, .support (SupportBatch42.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok1 (by rfl) (by rfl))⟩,
  ⟨18806, .support (SupportBatch42.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok2 (by rfl) (by rfl))⟩,
  ⟨18807, .support (SupportBatch42.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok2 (by rfl) (by rfl))⟩,
  ⟨18815, .support (SupportBatch42.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok2 (by rfl) (by rfl))⟩,
  ⟨18817, .support (SupportBatch42.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok2 (by rfl) (by rfl))⟩,
  ⟨18822, .support (SupportBatch42.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok3 (by rfl) (by rfl))⟩,
  ⟨18823, .support (SupportBatch42.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok3 (by rfl) (by rfl))⟩,
  ⟨18829, .support (SupportBatch42.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok3 (by rfl) (by rfl))⟩,
  ⟨18847, .support (SupportBatch42.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok3 (by rfl) (by rfl))⟩,
  ⟨18848, .support (SupportBatch42.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok4 (by rfl) (by rfl))⟩,
  ⟨18850, .support (SupportBatch42.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok4 (by rfl) (by rfl))⟩,
  ⟨18853, .support (SupportBatch42.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok4 (by rfl) (by rfl))⟩,
  ⟨18854, .support (SupportBatch42.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok4 (by rfl) (by rfl))⟩,
  ⟨18856, .support (SupportBatch42.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok5 (by rfl) (by rfl))⟩,
  ⟨18858, .support (SupportBatch42.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok5 (by rfl) (by rfl))⟩,
  ⟨18861, .support (SupportBatch42.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok5 (by rfl) (by rfl))⟩,
  ⟨18862, .support (SupportBatch42.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok5 (by rfl) (by rfl))⟩,
  ⟨18864, .support (SupportBatch42.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok6 (by rfl) (by rfl))⟩,
  ⟨18866, .support (SupportBatch42.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block136.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block136.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes136
