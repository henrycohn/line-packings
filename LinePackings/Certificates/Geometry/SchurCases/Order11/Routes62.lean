module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block62
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch20
public import LinePackings.Certificates.Cases.Order11.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes62
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10668, .support (SupportBatch20.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok42 (by rfl) (by rfl))⟩,
  ⟨10669, .support (SupportBatch20.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok42 (by rfl) (by rfl))⟩,
  ⟨10671, .support (SupportBatch20.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok43 (by rfl) (by rfl))⟩,
  ⟨10673, .support (SupportBatch20.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok43 (by rfl) (by rfl))⟩,
  ⟨10676, .support (SupportBatch20.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok43 (by rfl) (by rfl))⟩,
  ⟨10677, .support (SupportBatch20.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok43 (by rfl) (by rfl))⟩,
  ⟨10678, .support (SupportBatch20.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok44 (by rfl) (by rfl))⟩,
  ⟨10680, .support (SupportBatch20.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok44 (by rfl) (by rfl))⟩,
  ⟨10683, .support (SupportBatch20.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok44 (by rfl) (by rfl))⟩,
  ⟨10684, .support (SupportBatch20.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok44 (by rfl) (by rfl))⟩,
  ⟨10685, .support (SupportBatch20.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok45 (by rfl) (by rfl))⟩,
  ⟨10686, .support (SupportBatch20.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok45 (by rfl) (by rfl))⟩,
  ⟨10687, .support (SupportBatch20.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok45 (by rfl) (by rfl))⟩,
  ⟨10689, .support (SupportBatch20.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok45 (by rfl) (by rfl))⟩,
  ⟨10690, .support (SupportBatch20.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok46 (by rfl) (by rfl))⟩,
  ⟨10692, .support (SupportBatch20.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok46 (by rfl) (by rfl))⟩,
  ⟨10693, .support (SupportBatch20.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok46 (by rfl) (by rfl))⟩,
  ⟨10694, .support (SupportBatch20.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok46 (by rfl) (by rfl))⟩,
  ⟨10695, .support (SupportBatch20.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok47 (by rfl) (by rfl))⟩,
  ⟨10696, .support (SupportBatch20.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok47 (by rfl) (by rfl))⟩,
  ⟨10697, .support (SupportBatch20.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok47 (by rfl) (by rfl))⟩,
  ⟨10699, .support (SupportBatch20.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok48 (by rfl) (by rfl))⟩,
  ⟨10700, .support (SupportBatch20.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok48 (by rfl) (by rfl))⟩,
  ⟨10701, .support (SupportBatch20.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok48 (by rfl) (by rfl))⟩,
  ⟨10702, .support (SupportBatch20.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok48 (by rfl) (by rfl))⟩,
  ⟨10704, .support (SupportBatch20.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok49 (by rfl) (by rfl))⟩,
  ⟨10707, .support (SupportBatch20.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok49 (by rfl) (by rfl))⟩,
  ⟨10709, .support (SupportBatch20.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok49 (by rfl) (by rfl))⟩,
  ⟨10710, .support (SupportBatch20.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok49 (by rfl) (by rfl))⟩,
  ⟨10714, .support (SupportBatch21.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok0 (by rfl) (by rfl))⟩,
  ⟨10715, .support (SupportBatch21.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok0 (by rfl) (by rfl))⟩,
  ⟨10716, .support (SupportBatch21.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok0 (by rfl) (by rfl))⟩,
  ⟨10717, .support (SupportBatch21.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok0 (by rfl) (by rfl))⟩,
  ⟨10718, .support (SupportBatch21.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok1 (by rfl) (by rfl))⟩,
  ⟨10719, .support (SupportBatch21.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok1 (by rfl) (by rfl))⟩,
  ⟨10721, .support (SupportBatch21.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok1 (by rfl) (by rfl))⟩,
  ⟨10722, .support (SupportBatch21.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok1 (by rfl) (by rfl))⟩,
  ⟨10724, .support (SupportBatch21.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok2 (by rfl) (by rfl))⟩,
  ⟨10725, .support (SupportBatch21.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok2 (by rfl) (by rfl))⟩,
  ⟨10729, .support (SupportBatch21.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok2 (by rfl) (by rfl))⟩,
  ⟨10730, .positive (stress1Chunk_sound StressBatch1.ok9 10730 (by decide))⟩,
  ⟨10731, .support (SupportBatch21.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok2 (by rfl) (by rfl))⟩,
  ⟨10733, .support (SupportBatch21.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok3 (by rfl) (by rfl))⟩,
  ⟨10736, .support (SupportBatch21.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok3 (by rfl) (by rfl))⟩,
  ⟨10738, .support (SupportBatch21.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok3 (by rfl) (by rfl))⟩,
  ⟨10740, .support (SupportBatch21.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok3 (by rfl) (by rfl))⟩,
  ⟨10742, .support (SupportBatch21.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok4 (by rfl) (by rfl))⟩,
  ⟨10749, .support (SupportBatch21.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok4 (by rfl) (by rfl))⟩,
  ⟨10750, .support (SupportBatch21.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok4 (by rfl) (by rfl))⟩,
  ⟨10751, .support (SupportBatch21.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok5 (by rfl) (by rfl))⟩,
  ⟨10752, .support (SupportBatch21.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok5 (by rfl) (by rfl))⟩,
  ⟨10754, .support (SupportBatch21.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok5 (by rfl) (by rfl))⟩,
  ⟨10755, .support (SupportBatch21.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok6 (by rfl) (by rfl))⟩,
  ⟨10756, .support (SupportBatch21.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block62.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block62.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes62
