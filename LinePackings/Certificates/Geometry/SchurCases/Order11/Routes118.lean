module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block118
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch36
public import LinePackings.Certificates.Cases.Order11.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes118
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16744, .support (SupportBatch36.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok45 (by rfl) (by rfl))⟩,
  ⟨16747, .support (SupportBatch36.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok45 (by rfl) (by rfl))⟩,
  ⟨16750, .support (SupportBatch36.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok45 (by rfl) (by rfl))⟩,
  ⟨16753, .support (SupportBatch36.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok45 (by rfl) (by rfl))⟩,
  ⟨16754, .support (SupportBatch36.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok46 (by rfl) (by rfl))⟩,
  ⟨16755, .support (SupportBatch36.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok46 (by rfl) (by rfl))⟩,
  ⟨16756, .support (SupportBatch36.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok46 (by rfl) (by rfl))⟩,
  ⟨16759, .support (SupportBatch36.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok47 (by rfl) (by rfl))⟩,
  ⟨16762, .support (SupportBatch36.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok47 (by rfl) (by rfl))⟩,
  ⟨16764, .support (SupportBatch36.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok47 (by rfl) (by rfl))⟩,
  ⟨16771, .positive (stress1Chunk_sound StressBatch2.ok5 16771 (by decide))⟩,
  ⟨16772, .support (SupportBatch36.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok48 (by rfl) (by rfl))⟩,
  ⟨16773, .support (SupportBatch36.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok48 (by rfl) (by rfl))⟩,
  ⟨16774, .support (SupportBatch36.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok48 (by rfl) (by rfl))⟩,
  ⟨16777, .support (SupportBatch36.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok49 (by rfl) (by rfl))⟩,
  ⟨16779, .support (SupportBatch36.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok49 (by rfl) (by rfl))⟩,
  ⟨16787, .support (SupportBatch36.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok49 (by rfl) (by rfl))⟩,
  ⟨16791, .support (SupportBatch36.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok49 (by rfl) (by rfl))⟩,
  ⟨16792, .support (SupportBatch37.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok0 (by rfl) (by rfl))⟩,
  ⟨16794, .support (SupportBatch37.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok0 (by rfl) (by rfl))⟩,
  ⟨16797, .support (SupportBatch37.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok0 (by rfl) (by rfl))⟩,
  ⟨16798, .support (SupportBatch37.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok0 (by rfl) (by rfl))⟩,
  ⟨16799, .support (SupportBatch37.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok1 (by rfl) (by rfl))⟩,
  ⟨16800, .support (SupportBatch37.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok1 (by rfl) (by rfl))⟩,
  ⟨16801, .support (SupportBatch37.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok1 (by rfl) (by rfl))⟩,
  ⟨16802, .support (SupportBatch37.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok1 (by rfl) (by rfl))⟩,
  ⟨16804, .support (SupportBatch37.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok2 (by rfl) (by rfl))⟩,
  ⟨16805, .support (SupportBatch37.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok2 (by rfl) (by rfl))⟩,
  ⟨16807, .support (SupportBatch37.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok2 (by rfl) (by rfl))⟩,
  ⟨16808, .support (SupportBatch37.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok2 (by rfl) (by rfl))⟩,
  ⟨16809, .support (SupportBatch37.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok3 (by rfl) (by rfl))⟩,
  ⟨16810, .support (SupportBatch37.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok3 (by rfl) (by rfl))⟩,
  ⟨16811, .support (SupportBatch37.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok3 (by rfl) (by rfl))⟩,
  ⟨16812, .support (SupportBatch37.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok3 (by rfl) (by rfl))⟩,
  ⟨16813, .support (SupportBatch37.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok4 (by rfl) (by rfl))⟩,
  ⟨16814, .support (SupportBatch37.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok4 (by rfl) (by rfl))⟩,
  ⟨16815, .support (SupportBatch37.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok4 (by rfl) (by rfl))⟩,
  ⟨16816, .support (SupportBatch37.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok4 (by rfl) (by rfl))⟩,
  ⟨16817, .support (SupportBatch37.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok5 (by rfl) (by rfl))⟩,
  ⟨16818, .support (SupportBatch37.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok5 (by rfl) (by rfl))⟩,
  ⟨16819, .support (SupportBatch37.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok5 (by rfl) (by rfl))⟩,
  ⟨16820, .support (SupportBatch37.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok5 (by rfl) (by rfl))⟩,
  ⟨16821, .support (SupportBatch37.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok6 (by rfl) (by rfl))⟩,
  ⟨16823, .support (SupportBatch37.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok6 (by rfl) (by rfl))⟩,
  ⟨16829, .support (SupportBatch37.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok6 (by rfl) (by rfl))⟩,
  ⟨16830, .support (SupportBatch37.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok7 (by rfl) (by rfl))⟩,
  ⟨16832, .support (SupportBatch37.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok7 (by rfl) (by rfl))⟩,
  ⟨16833, .support (SupportBatch37.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok7 (by rfl) (by rfl))⟩,
  ⟨16834, .support (SupportBatch37.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok7 (by rfl) (by rfl))⟩,
  ⟨16836, .support (SupportBatch37.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok8 (by rfl) (by rfl))⟩,
  ⟨16837, .support (SupportBatch37.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok8 (by rfl) (by rfl))⟩,
  ⟨16838, .support (SupportBatch37.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block118.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block118.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes118
