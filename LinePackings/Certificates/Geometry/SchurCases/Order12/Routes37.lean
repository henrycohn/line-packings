module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block37
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes37
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2705, .support (SupportBatch9.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨2706, .support (SupportBatch9.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok38 (by rfl) (by rfl))⟩,
  ⟨2707, .support (SupportBatch9.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨2708, .support (SupportBatch9.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨2709, .support (SupportBatch9.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨2710, .support (SupportBatch9.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok39 (by rfl) (by rfl))⟩,
  ⟨2711, .support (SupportBatch9.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨2712, .support (SupportBatch9.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨2713, .support (SupportBatch9.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨2714, .support (SupportBatch9.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok40 (by rfl) (by rfl))⟩,
  ⟨2715, .support (SupportBatch9.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨2718, .support (SupportBatch9.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨2719, .support (SupportBatch9.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨2720, .support (SupportBatch9.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok41 (by rfl) (by rfl))⟩,
  ⟨2721, .support (SupportBatch9.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨2722, .support (SupportBatch9.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨2723, .support (SupportBatch9.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨2724, .support (SupportBatch9.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok42 (by rfl) (by rfl))⟩,
  ⟨2726, .support (SupportBatch9.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨2727, .support (SupportBatch9.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨2729, .support (SupportBatch9.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨2730, .support (SupportBatch9.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok43 (by rfl) (by rfl))⟩,
  ⟨2731, .support (SupportBatch9.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨2732, .support (SupportBatch9.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨2733, .support (SupportBatch9.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨2734, .support (SupportBatch9.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok44 (by rfl) (by rfl))⟩,
  ⟨2735, .support (SupportBatch9.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨2736, .support (SupportBatch9.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨2737, .support (SupportBatch9.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨2738, .support (SupportBatch9.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok45 (by rfl) (by rfl))⟩,
  ⟨2740, .support (SupportBatch9.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨2741, .support (SupportBatch9.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨2742, .support (SupportBatch9.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨2743, .support (SupportBatch9.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok46 (by rfl) (by rfl))⟩,
  ⟨2744, .support (SupportBatch9.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨2745, .support (SupportBatch9.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨2746, .support (SupportBatch9.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨2747, .support (SupportBatch9.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok47 (by rfl) (by rfl))⟩,
  ⟨2748, .support (SupportBatch9.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block37.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block37.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes37
