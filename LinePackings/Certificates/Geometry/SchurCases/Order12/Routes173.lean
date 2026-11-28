module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block173
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes173
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10457, .support (SupportBatch38.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok0 (by rfl) (by rfl))⟩,
  ⟨10461, .support (SupportBatch38.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok1 (by rfl) (by rfl))⟩,
  ⟨10462, .support (SupportBatch38.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok1 (by rfl) (by rfl))⟩,
  ⟨10463, .support (SupportBatch38.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok1 (by rfl) (by rfl))⟩,
  ⟨10464, .support (SupportBatch38.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok2 (by rfl) (by rfl))⟩,
  ⟨10465, .support (SupportBatch38.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok2 (by rfl) (by rfl))⟩,
  ⟨10466, .support (SupportBatch38.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok2 (by rfl) (by rfl))⟩,
  ⟨10469, .support (SupportBatch38.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok2 (by rfl) (by rfl))⟩,
  ⟨10470, .support (SupportBatch38.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok3 (by rfl) (by rfl))⟩,
  ⟨10471, .support (SupportBatch38.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok3 (by rfl) (by rfl))⟩,
  ⟨10472, .support (SupportBatch38.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok3 (by rfl) (by rfl))⟩,
  ⟨10473, .support (SupportBatch38.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok3 (by rfl) (by rfl))⟩,
  ⟨10475, .support (SupportBatch38.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok4 (by rfl) (by rfl))⟩,
  ⟨10476, .support (SupportBatch38.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok4 (by rfl) (by rfl))⟩,
  ⟨10477, .support (SupportBatch38.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok4 (by rfl) (by rfl))⟩,
  ⟨10483, .support (SupportBatch38.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok4 (by rfl) (by rfl))⟩,
  ⟨10484, .support (SupportBatch38.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok5 (by rfl) (by rfl))⟩,
  ⟨10485, .support (SupportBatch38.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok5 (by rfl) (by rfl))⟩,
  ⟨10486, .support (SupportBatch38.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok5 (by rfl) (by rfl))⟩,
  ⟨10487, .support (SupportBatch38.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok5 (by rfl) (by rfl))⟩,
  ⟨10488, .support (SupportBatch38.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok6 (by rfl) (by rfl))⟩,
  ⟨10489, .support (SupportBatch38.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok6 (by rfl) (by rfl))⟩,
  ⟨10490, .support (SupportBatch38.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok6 (by rfl) (by rfl))⟩,
  ⟨10491, .support (SupportBatch38.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok6 (by rfl) (by rfl))⟩,
  ⟨10492, .support (SupportBatch38.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok7 (by rfl) (by rfl))⟩,
  ⟨10493, .support (SupportBatch38.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok7 (by rfl) (by rfl))⟩,
  ⟨10494, .support (SupportBatch38.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok7 (by rfl) (by rfl))⟩,
  ⟨10495, .support (SupportBatch38.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok7 (by rfl) (by rfl))⟩,
  ⟨10496, .support (SupportBatch38.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block173.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block173.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes173
