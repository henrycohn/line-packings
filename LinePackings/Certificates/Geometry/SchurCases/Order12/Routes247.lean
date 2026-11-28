module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block247
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes247
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14195, .support (SupportBatch52.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok2 (by rfl) (by rfl))⟩,
  ⟨14196, .support (SupportBatch52.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok2 (by rfl) (by rfl))⟩,
  ⟨14198, .support (SupportBatch52.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok3 (by rfl) (by rfl))⟩,
  ⟨14201, .support (SupportBatch52.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok3 (by rfl) (by rfl))⟩,
  ⟨14202, .support (SupportBatch52.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok4 (by rfl) (by rfl))⟩,
  ⟨14208, .support (SupportBatch52.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok5 (by rfl) (by rfl))⟩,
  ⟨14210, .support (SupportBatch52.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok5 (by rfl) (by rfl))⟩,
  ⟨14211, .support (SupportBatch52.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok5 (by rfl) (by rfl))⟩,
  ⟨14212, .support (SupportBatch52.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok6 (by rfl) (by rfl))⟩,
  ⟨14213, .support (SupportBatch52.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok6 (by rfl) (by rfl))⟩,
  ⟨14214, .support (SupportBatch52.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok6 (by rfl) (by rfl))⟩,
  ⟨14215, .support (SupportBatch52.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok6 (by rfl) (by rfl))⟩,
  ⟨14216, .support (SupportBatch52.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok7 (by rfl) (by rfl))⟩,
  ⟨14217, .support (SupportBatch52.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok7 (by rfl) (by rfl))⟩,
  ⟨14218, .support (SupportBatch52.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok7 (by rfl) (by rfl))⟩,
  ⟨14219, .support (SupportBatch52.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok7 (by rfl) (by rfl))⟩,
  ⟨14221, .support (SupportBatch52.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok8 (by rfl) (by rfl))⟩,
  ⟨14223, .support (SupportBatch52.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok8 (by rfl) (by rfl))⟩,
  ⟨14224, .support (SupportBatch52.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok8 (by rfl) (by rfl))⟩,
  ⟨14226, .support (SupportBatch52.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok9 (by rfl) (by rfl))⟩,
  ⟨14231, .support (SupportBatch52.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok9 (by rfl) (by rfl))⟩,
  ⟨14232, .support (SupportBatch52.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok9 (by rfl) (by rfl))⟩,
  ⟨14238, .support (SupportBatch52.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok9 (by rfl) (by rfl))⟩,
  ⟨14240, .support (SupportBatch52.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok10 (by rfl) (by rfl))⟩,
  ⟨14241, .support (SupportBatch52.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok10 (by rfl) (by rfl))⟩,
  ⟨14242, .support (SupportBatch52.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok10 (by rfl) (by rfl))⟩,
  ⟨14243, .support (SupportBatch52.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok10 (by rfl) (by rfl))⟩,
  ⟨14244, .support (SupportBatch52.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok11 (by rfl) (by rfl))⟩,
  ⟨14246, .support (SupportBatch52.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok11 (by rfl) (by rfl))⟩,
  ⟨14247, .support (SupportBatch52.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok11 (by rfl) (by rfl))⟩,
  ⟨14248, .support (SupportBatch52.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok11 (by rfl) (by rfl))⟩,
  ⟨14249, .support (SupportBatch52.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok12 (by rfl) (by rfl))⟩,
  ⟨14251, .support (SupportBatch52.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block247.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block247.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes247
