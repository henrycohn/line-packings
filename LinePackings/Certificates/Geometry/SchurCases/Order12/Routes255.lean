module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block255
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch53
public import LinePackings.Certificates.Cases.Order12.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes255
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14888, .support (SupportBatch53.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok47 (by rfl) (by rfl))⟩,
  ⟨14889, .support (SupportBatch53.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok48 (by rfl) (by rfl))⟩,
  ⟨14890, .support (SupportBatch53.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok48 (by rfl) (by rfl))⟩,
  ⟨14891, .support (SupportBatch53.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok48 (by rfl) (by rfl))⟩,
  ⟨14892, .support (SupportBatch53.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok48 (by rfl) (by rfl))⟩,
  ⟨14895, .support (SupportBatch53.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok49 (by rfl) (by rfl))⟩,
  ⟨14899, .support (SupportBatch53.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok49 (by rfl) (by rfl))⟩,
  ⟨14900, .support (SupportBatch53.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok49 (by rfl) (by rfl))⟩,
  ⟨14902, .support (SupportBatch53.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok49 (by rfl) (by rfl))⟩,
  ⟨14905, .support (SupportBatch54.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok0 (by rfl) (by rfl))⟩,
  ⟨14909, .support (SupportBatch54.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok0 (by rfl) (by rfl))⟩,
  ⟨14913, .support (SupportBatch54.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok0 (by rfl) (by rfl))⟩,
  ⟨14915, .support (SupportBatch54.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok0 (by rfl) (by rfl))⟩,
  ⟨14920, .support (SupportBatch54.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok1 (by rfl) (by rfl))⟩,
  ⟨14931, .support (SupportBatch54.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok2 (by rfl) (by rfl))⟩,
  ⟨14933, .support (SupportBatch54.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok3 (by rfl) (by rfl))⟩,
  ⟨14934, .support (SupportBatch54.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok3 (by rfl) (by rfl))⟩,
  ⟨14935, .support (SupportBatch54.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok3 (by rfl) (by rfl))⟩,
  ⟨14936, .support (SupportBatch54.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok3 (by rfl) (by rfl))⟩,
  ⟨14937, .support (SupportBatch54.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok4 (by rfl) (by rfl))⟩,
  ⟨14940, .support (SupportBatch54.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok4 (by rfl) (by rfl))⟩,
  ⟨14948, .support (SupportBatch54.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok6 (by rfl) (by rfl))⟩,
  ⟨14952, .support (SupportBatch54.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok7 (by rfl) (by rfl))⟩,
  ⟨14953, .support (SupportBatch54.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok7 (by rfl) (by rfl))⟩,
  ⟨14954, .support (SupportBatch54.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok7 (by rfl) (by rfl))⟩,
  ⟨14955, .support (SupportBatch54.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok7 (by rfl) (by rfl))⟩,
  ⟨14957, .support (SupportBatch54.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok8 (by rfl) (by rfl))⟩,
  ⟨14958, .support (SupportBatch54.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok8 (by rfl) (by rfl))⟩,
  ⟨14959, .support (SupportBatch54.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok8 (by rfl) (by rfl))⟩,
  ⟨14961, .support (SupportBatch54.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok8 (by rfl) (by rfl))⟩,
  ⟨14962, .support (SupportBatch54.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok9 (by rfl) (by rfl))⟩,
  ⟨14964, .support (SupportBatch54.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok9 (by rfl) (by rfl))⟩,
  ⟨14965, .support (SupportBatch54.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok9 (by rfl) (by rfl))⟩,
  ⟨14966, .support (SupportBatch54.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok9 (by rfl) (by rfl))⟩,
  ⟨14967, .support (SupportBatch54.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok10 (by rfl) (by rfl))⟩,
  ⟨14968, .support (SupportBatch54.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block255.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block255.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes255
