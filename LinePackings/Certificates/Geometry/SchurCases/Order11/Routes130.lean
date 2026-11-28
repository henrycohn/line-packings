module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block130
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes130
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17666, .support (SupportBatch40.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok5 (by rfl) (by rfl))⟩,
  ⟨17668, .support (SupportBatch40.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok5 (by rfl) (by rfl))⟩,
  ⟨17672, .support (SupportBatch40.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok6 (by rfl) (by rfl))⟩,
  ⟨17673, .support (SupportBatch40.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok6 (by rfl) (by rfl))⟩,
  ⟨17674, .support (SupportBatch40.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok6 (by rfl) (by rfl))⟩,
  ⟨17675, .support (SupportBatch40.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok6 (by rfl) (by rfl))⟩,
  ⟨17676, .support (SupportBatch40.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok7 (by rfl) (by rfl))⟩,
  ⟨17677, .support (SupportBatch40.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok7 (by rfl) (by rfl))⟩,
  ⟨17678, .support (SupportBatch40.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok7 (by rfl) (by rfl))⟩,
  ⟨17679, .support (SupportBatch40.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok7 (by rfl) (by rfl))⟩,
  ⟨17680, .support (SupportBatch40.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok8 (by rfl) (by rfl))⟩,
  ⟨17681, .support (SupportBatch40.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok8 (by rfl) (by rfl))⟩,
  ⟨17682, .support (SupportBatch40.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok8 (by rfl) (by rfl))⟩,
  ⟨17685, .support (SupportBatch40.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok8 (by rfl) (by rfl))⟩,
  ⟨17686, .support (SupportBatch40.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok9 (by rfl) (by rfl))⟩,
  ⟨17688, .support (SupportBatch40.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok9 (by rfl) (by rfl))⟩,
  ⟨17689, .support (SupportBatch40.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok9 (by rfl) (by rfl))⟩,
  ⟨17690, .support (SupportBatch40.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok9 (by rfl) (by rfl))⟩,
  ⟨17691, .support (SupportBatch40.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok10 (by rfl) (by rfl))⟩,
  ⟨17692, .support (SupportBatch40.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok10 (by rfl) (by rfl))⟩,
  ⟨17696, .support (SupportBatch40.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok10 (by rfl) (by rfl))⟩,
  ⟨17697, .support (SupportBatch40.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok10 (by rfl) (by rfl))⟩,
  ⟨17698, .support (SupportBatch40.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok11 (by rfl) (by rfl))⟩,
  ⟨17699, .support (SupportBatch40.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok11 (by rfl) (by rfl))⟩,
  ⟨17700, .support (SupportBatch40.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok11 (by rfl) (by rfl))⟩,
  ⟨17701, .support (SupportBatch40.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok11 (by rfl) (by rfl))⟩,
  ⟨17702, .support (SupportBatch40.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok12 (by rfl) (by rfl))⟩,
  ⟨17703, .support (SupportBatch40.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok12 (by rfl) (by rfl))⟩,
  ⟨17704, .support (SupportBatch40.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok12 (by rfl) (by rfl))⟩,
  ⟨17706, .support (SupportBatch40.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok12 (by rfl) (by rfl))⟩,
  ⟨17707, .support (SupportBatch40.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok13 (by rfl) (by rfl))⟩,
  ⟨17708, .support (SupportBatch40.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok13 (by rfl) (by rfl))⟩,
  ⟨17711, .support (SupportBatch40.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok13 (by rfl) (by rfl))⟩,
  ⟨17713, .support (SupportBatch40.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok13 (by rfl) (by rfl))⟩,
  ⟨17715, .support (SupportBatch40.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok14 (by rfl) (by rfl))⟩,
  ⟨17718, .support (SupportBatch40.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok14 (by rfl) (by rfl))⟩,
  ⟨17719, .support (SupportBatch40.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok14 (by rfl) (by rfl))⟩,
  ⟨17720, .support (SupportBatch40.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok14 (by rfl) (by rfl))⟩,
  ⟨17721, .support (SupportBatch40.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok15 (by rfl) (by rfl))⟩,
  ⟨17722, .support (SupportBatch40.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok15 (by rfl) (by rfl))⟩,
  ⟨17724, .support (SupportBatch40.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok15 (by rfl) (by rfl))⟩,
  ⟨17730, .support (SupportBatch40.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok16 (by rfl) (by rfl))⟩,
  ⟨17732, .support (SupportBatch40.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok16 (by rfl) (by rfl))⟩,
  ⟨17733, .support (SupportBatch40.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok16 (by rfl) (by rfl))⟩,
  ⟨17734, .support (SupportBatch40.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok16 (by rfl) (by rfl))⟩,
  ⟨17735, .support (SupportBatch40.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok17 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block130.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block130.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes130
