module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block195
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch54
public import LinePackings.Certificates.Cases.Order11.SupportBatch55

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes195
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨33420, .support (SupportBatch54.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok46 (by rfl) (by rfl))⟩,
  ⟨33424, .support (SupportBatch54.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok47 (by rfl) (by rfl))⟩,
  ⟨33428, .support (SupportBatch54.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok47 (by rfl) (by rfl))⟩,
  ⟨33506, .support (SupportBatch54.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok47 (by rfl) (by rfl))⟩,
  ⟨33512, .support (SupportBatch54.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok47 (by rfl) (by rfl))⟩,
  ⟨33514, .support (SupportBatch54.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok48 (by rfl) (by rfl))⟩,
  ⟨33516, .support (SupportBatch54.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok48 (by rfl) (by rfl))⟩,
  ⟨33522, .support (SupportBatch54.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok48 (by rfl) (by rfl))⟩,
  ⟨33526, .support (SupportBatch54.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok48 (by rfl) (by rfl))⟩,
  ⟨33530, .support (SupportBatch54.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok49 (by rfl) (by rfl))⟩,
  ⟨33534, .support (SupportBatch54.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok49 (by rfl) (by rfl))⟩,
  ⟨33557, .support (SupportBatch55.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok0 (by rfl) (by rfl))⟩,
  ⟨33593, .support (SupportBatch55.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok1 (by rfl) (by rfl))⟩,
  ⟨33606, .support (SupportBatch55.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok1 (by rfl) (by rfl))⟩,
  ⟨33611, .support (SupportBatch55.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok2 (by rfl) (by rfl))⟩,
  ⟨33618, .support (SupportBatch55.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok2 (by rfl) (by rfl))⟩,
  ⟨33636, .support (SupportBatch55.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok2 (by rfl) (by rfl))⟩,
  ⟨33661, .support (SupportBatch55.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok3 (by rfl) (by rfl))⟩,
  ⟨33672, .support (SupportBatch55.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok3 (by rfl) (by rfl))⟩,
  ⟨33674, .support (SupportBatch55.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok3 (by rfl) (by rfl))⟩,
  ⟨33676, .support (SupportBatch55.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok3 (by rfl) (by rfl))⟩,
  ⟨33681, .support (SupportBatch55.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok4 (by rfl) (by rfl))⟩,
  ⟨33682, .support (SupportBatch55.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok4 (by rfl) (by rfl))⟩,
  ⟨33693, .support (SupportBatch55.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok4 (by rfl) (by rfl))⟩,
  ⟨33695, .support (SupportBatch55.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok4 (by rfl) (by rfl))⟩,
  ⟨33711, .support (SupportBatch55.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok5 (by rfl) (by rfl))⟩,
  ⟨33719, .support (SupportBatch55.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok5 (by rfl) (by rfl))⟩,
  ⟨33723, .support (SupportBatch55.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok5 (by rfl) (by rfl))⟩,
  ⟨33727, .support (SupportBatch55.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok6 (by rfl) (by rfl))⟩,
  ⟨33729, .support (SupportBatch55.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok6 (by rfl) (by rfl))⟩,
  ⟨33732, .support (SupportBatch55.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok6 (by rfl) (by rfl))⟩,
  ⟨33734, .support (SupportBatch55.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok6 (by rfl) (by rfl))⟩,
  ⟨33737, .support (SupportBatch55.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok7 (by rfl) (by rfl))⟩,
  ⟨33757, .support (SupportBatch55.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok7 (by rfl) (by rfl))⟩,
  ⟨33763, .support (SupportBatch55.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok8 (by rfl) (by rfl))⟩,
  ⟨33764, .support (SupportBatch55.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok8 (by rfl) (by rfl))⟩,
  ⟨33770, .support (SupportBatch55.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok8 (by rfl) (by rfl))⟩,
  ⟨33828, .support (SupportBatch55.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok8 (by rfl) (by rfl))⟩,
  ⟨33829, .support (SupportBatch55.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok9 (by rfl) (by rfl))⟩,
  ⟨33830, .support (SupportBatch55.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok9 (by rfl) (by rfl))⟩,
  ⟨33833, .support (SupportBatch55.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok9 (by rfl) (by rfl))⟩,
  ⟨33836, .support (SupportBatch55.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok9 (by rfl) (by rfl))⟩,
  ⟨33837, .support (SupportBatch55.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok10 (by rfl) (by rfl))⟩,
  ⟨33840, .support (SupportBatch55.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok10 (by rfl) (by rfl))⟩,
  ⟨33843, .support (SupportBatch55.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok10 (by rfl) (by rfl))⟩,
  ⟨33844, .support (SupportBatch55.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok11 (by rfl) (by rfl))⟩,
  ⟨33849, .support (SupportBatch55.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok11 (by rfl) (by rfl))⟩,
  ⟨33851, .support (SupportBatch55.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok11 (by rfl) (by rfl))⟩,
  ⟨33860, .support (SupportBatch55.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok12 (by rfl) (by rfl))⟩,
  ⟨33879, .support (SupportBatch55.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok13 (by rfl) (by rfl))⟩,
  ⟨33880, .support (SupportBatch55.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok14 (by rfl) (by rfl))⟩,
  ⟨33887, .support (SupportBatch55.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok14 (by rfl) (by rfl))⟩,
  ⟨33891, .support (SupportBatch55.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok14 (by rfl) (by rfl))⟩,
  ⟨33895, .support (SupportBatch55.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block195.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block195.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes195
