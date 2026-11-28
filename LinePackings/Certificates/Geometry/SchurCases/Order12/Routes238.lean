module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block238
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes238
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13478, .support (SupportBatch50.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok5 (by rfl) (by rfl))⟩,
  ⟨13479, .support (SupportBatch50.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok5 (by rfl) (by rfl))⟩,
  ⟨13480, .support (SupportBatch50.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok6 (by rfl) (by rfl))⟩,
  ⟨13481, .support (SupportBatch50.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok6 (by rfl) (by rfl))⟩,
  ⟨13483, .support (SupportBatch50.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok6 (by rfl) (by rfl))⟩,
  ⟨13484, .support (SupportBatch50.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok6 (by rfl) (by rfl))⟩,
  ⟨13485, .support (SupportBatch50.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok7 (by rfl) (by rfl))⟩,
  ⟨13486, .support (SupportBatch50.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok7 (by rfl) (by rfl))⟩,
  ⟨13488, .support (SupportBatch50.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok7 (by rfl) (by rfl))⟩,
  ⟨13491, .support (SupportBatch50.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok7 (by rfl) (by rfl))⟩,
  ⟨13492, .support (SupportBatch50.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok8 (by rfl) (by rfl))⟩,
  ⟨13493, .support (SupportBatch50.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok8 (by rfl) (by rfl))⟩,
  ⟨13494, .support (SupportBatch50.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok8 (by rfl) (by rfl))⟩,
  ⟨13495, .support (SupportBatch50.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok8 (by rfl) (by rfl))⟩,
  ⟨13496, .support (SupportBatch50.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok9 (by rfl) (by rfl))⟩,
  ⟨13497, .support (SupportBatch50.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok9 (by rfl) (by rfl))⟩,
  ⟨13499, .support (SupportBatch50.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok9 (by rfl) (by rfl))⟩,
  ⟨13503, .support (SupportBatch50.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok9 (by rfl) (by rfl))⟩,
  ⟨13505, .support (SupportBatch50.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok10 (by rfl) (by rfl))⟩,
  ⟨13515, .support (SupportBatch50.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok10 (by rfl) (by rfl))⟩,
  ⟨13521, .support (SupportBatch50.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok10 (by rfl) (by rfl))⟩,
  ⟨13523, .support (SupportBatch50.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok10 (by rfl) (by rfl))⟩,
  ⟨13527, .support (SupportBatch50.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok11 (by rfl) (by rfl))⟩,
  ⟨13528, .support (SupportBatch50.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok11 (by rfl) (by rfl))⟩,
  ⟨13529, .support (SupportBatch50.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok11 (by rfl) (by rfl))⟩,
  ⟨13530, .support (SupportBatch50.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok11 (by rfl) (by rfl))⟩,
  ⟨13532, .support (SupportBatch50.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok12 (by rfl) (by rfl))⟩,
  ⟨13536, .support (SupportBatch50.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok12 (by rfl) (by rfl))⟩,
  ⟨13537, .support (SupportBatch50.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok12 (by rfl) (by rfl))⟩,
  ⟨13539, .support (SupportBatch50.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok12 (by rfl) (by rfl))⟩,
  ⟨13541, .support (SupportBatch50.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok13 (by rfl) (by rfl))⟩,
  ⟨13543, .support (SupportBatch50.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok13 (by rfl) (by rfl))⟩,
  ⟨13547, .support (SupportBatch50.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok13 (by rfl) (by rfl))⟩,
  ⟨13548, .support (SupportBatch50.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok13 (by rfl) (by rfl))⟩,
  ⟨13551, .support (SupportBatch50.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block238.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block238.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes238
