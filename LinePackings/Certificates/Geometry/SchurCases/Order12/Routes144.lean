module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block144
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes144
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9241, .support (SupportBatch33.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok6 (by rfl) (by rfl))⟩,
  ⟨9242, .support (SupportBatch33.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok6 (by rfl) (by rfl))⟩,
  ⟨9243, .support (SupportBatch33.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok6 (by rfl) (by rfl))⟩,
  ⟨9244, .support (SupportBatch33.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok7 (by rfl) (by rfl))⟩,
  ⟨9245, .support (SupportBatch33.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok7 (by rfl) (by rfl))⟩,
  ⟨9247, .support (SupportBatch33.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok7 (by rfl) (by rfl))⟩,
  ⟨9251, .support (SupportBatch33.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok7 (by rfl) (by rfl))⟩,
  ⟨9253, .support (SupportBatch33.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok8 (by rfl) (by rfl))⟩,
  ⟨9254, .support (SupportBatch33.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok8 (by rfl) (by rfl))⟩,
  ⟨9255, .support (SupportBatch33.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok8 (by rfl) (by rfl))⟩,
  ⟨9257, .support (SupportBatch33.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok8 (by rfl) (by rfl))⟩,
  ⟨9258, .support (SupportBatch33.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok9 (by rfl) (by rfl))⟩,
  ⟨9259, .support (SupportBatch33.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok9 (by rfl) (by rfl))⟩,
  ⟨9260, .support (SupportBatch33.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok9 (by rfl) (by rfl))⟩,
  ⟨9261, .support (SupportBatch33.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok9 (by rfl) (by rfl))⟩,
  ⟨9262, .support (SupportBatch33.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok10 (by rfl) (by rfl))⟩,
  ⟨9264, .support (SupportBatch33.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok10 (by rfl) (by rfl))⟩,
  ⟨9265, .support (SupportBatch33.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok10 (by rfl) (by rfl))⟩,
  ⟨9267, .support (SupportBatch33.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok10 (by rfl) (by rfl))⟩,
  ⟨9268, .support (SupportBatch33.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok11 (by rfl) (by rfl))⟩,
  ⟨9269, .support (SupportBatch33.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok11 (by rfl) (by rfl))⟩,
  ⟨9270, .support (SupportBatch33.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok11 (by rfl) (by rfl))⟩,
  ⟨9271, .support (SupportBatch33.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok11 (by rfl) (by rfl))⟩,
  ⟨9272, .support (SupportBatch33.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok12 (by rfl) (by rfl))⟩,
  ⟨9273, .support (SupportBatch33.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok12 (by rfl) (by rfl))⟩,
  ⟨9274, .support (SupportBatch33.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok12 (by rfl) (by rfl))⟩,
  ⟨9275, .support (SupportBatch33.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok12 (by rfl) (by rfl))⟩,
  ⟨9277, .support (SupportBatch33.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok13 (by rfl) (by rfl))⟩,
  ⟨9292, .support (SupportBatch33.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok13 (by rfl) (by rfl))⟩,
  ⟨9293, .support (SupportBatch33.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block144.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block144.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes144
