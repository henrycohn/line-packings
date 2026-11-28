module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block39
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes39
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨7383, .support (SupportBatch14.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok0 (by rfl) (by rfl))⟩,
  ⟨7384, .support (SupportBatch14.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok0 (by rfl) (by rfl))⟩,
  ⟨7385, .support (SupportBatch14.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok0 (by rfl) (by rfl))⟩,
  ⟨7387, .support (SupportBatch14.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok1 (by rfl) (by rfl))⟩,
  ⟨7390, .support (SupportBatch14.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok1 (by rfl) (by rfl))⟩,
  ⟨7393, .support (SupportBatch14.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok1 (by rfl) (by rfl))⟩,
  ⟨7395, .support (SupportBatch14.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok2 (by rfl) (by rfl))⟩,
  ⟨7401, .support (SupportBatch14.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok2 (by rfl) (by rfl))⟩,
  ⟨7403, .support (SupportBatch14.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok2 (by rfl) (by rfl))⟩,
  ⟨7405, .support (SupportBatch14.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok2 (by rfl) (by rfl))⟩,
  ⟨7407, .support (SupportBatch14.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok3 (by rfl) (by rfl))⟩,
  ⟨7409, .support (SupportBatch14.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok3 (by rfl) (by rfl))⟩,
  ⟨7410, .support (SupportBatch14.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok3 (by rfl) (by rfl))⟩,
  ⟨7411, .support (SupportBatch14.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok3 (by rfl) (by rfl))⟩,
  ⟨7414, .support (SupportBatch14.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok4 (by rfl) (by rfl))⟩,
  ⟨7417, .support (SupportBatch14.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok4 (by rfl) (by rfl))⟩,
  ⟨7418, .support (SupportBatch14.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok4 (by rfl) (by rfl))⟩,
  ⟨7419, .support (SupportBatch14.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok4 (by rfl) (by rfl))⟩,
  ⟨7420, .support (SupportBatch14.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok5 (by rfl) (by rfl))⟩,
  ⟨7421, .support (SupportBatch14.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok5 (by rfl) (by rfl))⟩,
  ⟨7422, .support (SupportBatch14.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok5 (by rfl) (by rfl))⟩,
  ⟨7423, .support (SupportBatch14.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok5 (by rfl) (by rfl))⟩,
  ⟨7424, .support (SupportBatch14.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok6 (by rfl) (by rfl))⟩,
  ⟨7426, .support (SupportBatch14.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok6 (by rfl) (by rfl))⟩,
  ⟨7428, .support (SupportBatch14.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok6 (by rfl) (by rfl))⟩,
  ⟨7429, .support (SupportBatch14.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok6 (by rfl) (by rfl))⟩,
  ⟨7430, .support (SupportBatch14.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok7 (by rfl) (by rfl))⟩,
  ⟨7432, .support (SupportBatch14.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok7 (by rfl) (by rfl))⟩,
  ⟨7436, .support (SupportBatch14.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok7 (by rfl) (by rfl))⟩,
  ⟨7440, .support (SupportBatch14.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok7 (by rfl) (by rfl))⟩,
  ⟨7443, .support (SupportBatch14.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok8 (by rfl) (by rfl))⟩,
  ⟨7445, .support (SupportBatch14.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok8 (by rfl) (by rfl))⟩,
  ⟨7446, .support (SupportBatch14.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok8 (by rfl) (by rfl))⟩,
  ⟨7454, .support (SupportBatch14.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok8 (by rfl) (by rfl))⟩,
  ⟨7455, .support (SupportBatch14.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok9 (by rfl) (by rfl))⟩,
  ⟨7456, .support (SupportBatch14.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok9 (by rfl) (by rfl))⟩,
  ⟨7457, .support (SupportBatch14.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok9 (by rfl) (by rfl))⟩,
  ⟨7458, .support (SupportBatch14.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok9 (by rfl) (by rfl))⟩,
  ⟨7459, .support (SupportBatch14.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok10 (by rfl) (by rfl))⟩,
  ⟨7460, .support (SupportBatch14.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok10 (by rfl) (by rfl))⟩,
  ⟨7461, .support (SupportBatch14.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok10 (by rfl) (by rfl))⟩,
  ⟨7463, .support (SupportBatch14.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch14.ok10 (by rfl) (by rfl))⟩,
  ⟨7464, .support (SupportBatch14.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok11 (by rfl) (by rfl))⟩,
  ⟨7465, .support (SupportBatch14.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch14.ok11 (by rfl) (by rfl))⟩,
  ⟨7467, .support (SupportBatch14.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch14.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block39.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block39.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes39
