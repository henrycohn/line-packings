module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block42
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch14
public import LinePackings.Certificates.Cases.Order11.SupportBatch15

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes42
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨7656, .support (SupportBatch14.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok35 (by rfl) (by rfl))⟩,
  ⟨7658, .support (SupportBatch14.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok35 (by rfl) (by rfl))⟩,
  ⟨7660, .support (SupportBatch14.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok36 (by rfl) (by rfl))⟩,
  ⟨7661, .support (SupportBatch14.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok36 (by rfl) (by rfl))⟩,
  ⟨7662, .support (SupportBatch14.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok36 (by rfl) (by rfl))⟩,
  ⟨7663, .support (SupportBatch14.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok36 (by rfl) (by rfl))⟩,
  ⟨7664, .support (SupportBatch14.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok37 (by rfl) (by rfl))⟩,
  ⟨7668, .support (SupportBatch14.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok37 (by rfl) (by rfl))⟩,
  ⟨7677, .support (SupportBatch14.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok37 (by rfl) (by rfl))⟩,
  ⟨7682, .support (SupportBatch14.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok38 (by rfl) (by rfl))⟩,
  ⟨7685, .support (SupportBatch14.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok38 (by rfl) (by rfl))⟩,
  ⟨7691, .support (SupportBatch14.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok38 (by rfl) (by rfl))⟩,
  ⟨7693, .support (SupportBatch14.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok38 (by rfl) (by rfl))⟩,
  ⟨7694, .support (SupportBatch14.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok39 (by rfl) (by rfl))⟩,
  ⟨7695, .support (SupportBatch14.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok39 (by rfl) (by rfl))⟩,
  ⟨7700, .support (SupportBatch14.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok40 (by rfl) (by rfl))⟩,
  ⟨7701, .support (SupportBatch14.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok40 (by rfl) (by rfl))⟩,
  ⟨7702, .support (SupportBatch14.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok40 (by rfl) (by rfl))⟩,
  ⟨7704, .support (SupportBatch14.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok40 (by rfl) (by rfl))⟩,
  ⟨7707, .support (SupportBatch14.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok41 (by rfl) (by rfl))⟩,
  ⟨7708, .support (SupportBatch14.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok41 (by rfl) (by rfl))⟩,
  ⟨7709, .support (SupportBatch14.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok41 (by rfl) (by rfl))⟩,
  ⟨7712, .support (SupportBatch14.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok42 (by rfl) (by rfl))⟩,
  ⟨7715, .support (SupportBatch14.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok42 (by rfl) (by rfl))⟩,
  ⟨7717, .support (SupportBatch14.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok43 (by rfl) (by rfl))⟩,
  ⟨7718, .support (SupportBatch14.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok43 (by rfl) (by rfl))⟩,
  ⟨7724, .support (SupportBatch14.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok43 (by rfl) (by rfl))⟩,
  ⟨7730, .support (SupportBatch14.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok44 (by rfl) (by rfl))⟩,
  ⟨7731, .support (SupportBatch14.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok44 (by rfl) (by rfl))⟩,
  ⟨7732, .support (SupportBatch14.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok44 (by rfl) (by rfl))⟩,
  ⟨7736, .support (SupportBatch14.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok44 (by rfl) (by rfl))⟩,
  ⟨7737, .support (SupportBatch14.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok45 (by rfl) (by rfl))⟩,
  ⟨7739, .support (SupportBatch14.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok45 (by rfl) (by rfl))⟩,
  ⟨7741, .support (SupportBatch14.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok45 (by rfl) (by rfl))⟩,
  ⟨7742, .support (SupportBatch14.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok45 (by rfl) (by rfl))⟩,
  ⟨7744, .support (SupportBatch14.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok46 (by rfl) (by rfl))⟩,
  ⟨7749, .support (SupportBatch14.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok46 (by rfl) (by rfl))⟩,
  ⟨7753, .support (SupportBatch14.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok46 (by rfl) (by rfl))⟩,
  ⟨7755, .support (SupportBatch14.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok46 (by rfl) (by rfl))⟩,
  ⟨7759, .support (SupportBatch14.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok47 (by rfl) (by rfl))⟩,
  ⟨7763, .support (SupportBatch14.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok47 (by rfl) (by rfl))⟩,
  ⟨7767, .support (SupportBatch14.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok47 (by rfl) (by rfl))⟩,
  ⟨7769, .support (SupportBatch14.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok47 (by rfl) (by rfl))⟩,
  ⟨7771, .support (SupportBatch14.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok48 (by rfl) (by rfl))⟩,
  ⟨7772, .support (SupportBatch14.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok48 (by rfl) (by rfl))⟩,
  ⟨7782, .support (SupportBatch14.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok48 (by rfl) (by rfl))⟩,
  ⟨7803, .support (SupportBatch14.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok49 (by rfl) (by rfl))⟩,
  ⟨7825, .support (SupportBatch14.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok49 (by rfl) (by rfl))⟩,
  ⟨7832, .support (SupportBatch14.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok49 (by rfl) (by rfl))⟩,
  ⟨7876, .support (SupportBatch14.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok49 (by rfl) (by rfl))⟩,
  ⟨7877, .support (SupportBatch15.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok0 (by rfl) (by rfl))⟩,
  ⟨7880, .support (SupportBatch15.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok0 (by rfl) (by rfl))⟩,
  ⟨7882, .support (SupportBatch15.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok0 (by rfl) (by rfl))⟩,
  ⟨7889, .support (SupportBatch15.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block42.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block42.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes42
