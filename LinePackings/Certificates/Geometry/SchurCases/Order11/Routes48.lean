module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block48
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch16
public import LinePackings.Certificates.Cases.Order11.SupportBatch17

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes48
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨8722, .support (SupportBatch16.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok35 (by rfl) (by rfl))⟩,
  ⟨8724, .support (SupportBatch16.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok35 (by rfl) (by rfl))⟩,
  ⟨8726, .support (SupportBatch16.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok36 (by rfl) (by rfl))⟩,
  ⟨8730, .support (SupportBatch16.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok36 (by rfl) (by rfl))⟩,
  ⟨8732, .support (SupportBatch16.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok36 (by rfl) (by rfl))⟩,
  ⟨8733, .support (SupportBatch16.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok36 (by rfl) (by rfl))⟩,
  ⟨8734, .support (SupportBatch16.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok37 (by rfl) (by rfl))⟩,
  ⟨8736, .support (SupportBatch16.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok37 (by rfl) (by rfl))⟩,
  ⟨8738, .support (SupportBatch16.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok37 (by rfl) (by rfl))⟩,
  ⟨8739, .support (SupportBatch16.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok37 (by rfl) (by rfl))⟩,
  ⟨8790, .support (SupportBatch16.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok38 (by rfl) (by rfl))⟩,
  ⟨8791, .support (SupportBatch16.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok38 (by rfl) (by rfl))⟩,
  ⟨8794, .support (SupportBatch16.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok38 (by rfl) (by rfl))⟩,
  ⟨8795, .support (SupportBatch16.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok38 (by rfl) (by rfl))⟩,
  ⟨8798, .support (SupportBatch16.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok39 (by rfl) (by rfl))⟩,
  ⟨8800, .support (SupportBatch16.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok39 (by rfl) (by rfl))⟩,
  ⟨8801, .support (SupportBatch16.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok39 (by rfl) (by rfl))⟩,
  ⟨8821, .support (SupportBatch16.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok39 (by rfl) (by rfl))⟩,
  ⟨8822, .support (SupportBatch16.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok40 (by rfl) (by rfl))⟩,
  ⟨8823, .support (SupportBatch16.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok40 (by rfl) (by rfl))⟩,
  ⟨8824, .support (SupportBatch16.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok40 (by rfl) (by rfl))⟩,
  ⟨8826, .support (SupportBatch16.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok40 (by rfl) (by rfl))⟩,
  ⟨8830, .support (SupportBatch16.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok41 (by rfl) (by rfl))⟩,
  ⟨8839, .support (SupportBatch16.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok41 (by rfl) (by rfl))⟩,
  ⟨8841, .support (SupportBatch16.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok41 (by rfl) (by rfl))⟩,
  ⟨8843, .support (SupportBatch16.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok41 (by rfl) (by rfl))⟩,
  ⟨8846, .support (SupportBatch16.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok42 (by rfl) (by rfl))⟩,
  ⟨8848, .support (SupportBatch16.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok42 (by rfl) (by rfl))⟩,
  ⟨8851, .support (SupportBatch16.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok42 (by rfl) (by rfl))⟩,
  ⟨8853, .support (SupportBatch16.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok42 (by rfl) (by rfl))⟩,
  ⟨8855, .support (SupportBatch16.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok43 (by rfl) (by rfl))⟩,
  ⟨8859, .support (SupportBatch16.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok43 (by rfl) (by rfl))⟩,
  ⟨8861, .support (SupportBatch16.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok43 (by rfl) (by rfl))⟩,
  ⟨8863, .support (SupportBatch16.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok43 (by rfl) (by rfl))⟩,
  ⟨8912, .support (SupportBatch16.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok44 (by rfl) (by rfl))⟩,
  ⟨8916, .support (SupportBatch16.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok44 (by rfl) (by rfl))⟩,
  ⟨8933, .support (SupportBatch16.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok44 (by rfl) (by rfl))⟩,
  ⟨8934, .support (SupportBatch16.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok44 (by rfl) (by rfl))⟩,
  ⟨8935, .support (SupportBatch16.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok45 (by rfl) (by rfl))⟩,
  ⟨8936, .support (SupportBatch16.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok45 (by rfl) (by rfl))⟩,
  ⟨8937, .support (SupportBatch16.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok45 (by rfl) (by rfl))⟩,
  ⟨8938, .support (SupportBatch16.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok45 (by rfl) (by rfl))⟩,
  ⟨8939, .support (SupportBatch16.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok46 (by rfl) (by rfl))⟩,
  ⟨8944, .support (SupportBatch16.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok46 (by rfl) (by rfl))⟩,
  ⟨8945, .support (SupportBatch16.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok46 (by rfl) (by rfl))⟩,
  ⟨8946, .support (SupportBatch16.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok46 (by rfl) (by rfl))⟩,
  ⟨8948, .support (SupportBatch16.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok47 (by rfl) (by rfl))⟩,
  ⟨8950, .support (SupportBatch16.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok47 (by rfl) (by rfl))⟩,
  ⟨8951, .support (SupportBatch16.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok47 (by rfl) (by rfl))⟩,
  ⟨8952, .support (SupportBatch16.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok47 (by rfl) (by rfl))⟩,
  ⟨8953, .support (SupportBatch16.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok48 (by rfl) (by rfl))⟩,
  ⟨8954, .support (SupportBatch16.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok48 (by rfl) (by rfl))⟩,
  ⟨8955, .support (SupportBatch16.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok48 (by rfl) (by rfl))⟩,
  ⟨8957, .support (SupportBatch16.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok48 (by rfl) (by rfl))⟩,
  ⟨8961, .support (SupportBatch16.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok49 (by rfl) (by rfl))⟩,
  ⟨8962, .support (SupportBatch16.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok49 (by rfl) (by rfl))⟩,
  ⟨8966, .support (SupportBatch16.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok49 (by rfl) (by rfl))⟩,
  ⟨8974, .support (SupportBatch16.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok49 (by rfl) (by rfl))⟩,
  ⟨8975, .support (SupportBatch17.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok0 (by rfl) (by rfl))⟩,
  ⟨8976, .support (SupportBatch17.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block48.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block48.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes48
