module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block114
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch35
public import LinePackings.Certificates.Cases.Order11.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes114
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16451, .support (SupportBatch35.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok46 (by rfl) (by rfl))⟩,
  ⟨16452, .support (SupportBatch35.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok47 (by rfl) (by rfl))⟩,
  ⟨16455, .support (SupportBatch35.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok47 (by rfl) (by rfl))⟩,
  ⟨16456, .support (SupportBatch35.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok47 (by rfl) (by rfl))⟩,
  ⟨16457, .support (SupportBatch35.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok47 (by rfl) (by rfl))⟩,
  ⟨16458, .support (SupportBatch35.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok48 (by rfl) (by rfl))⟩,
  ⟨16460, .support (SupportBatch35.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok48 (by rfl) (by rfl))⟩,
  ⟨16463, .support (SupportBatch35.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok48 (by rfl) (by rfl))⟩,
  ⟨16465, .support (SupportBatch35.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok48 (by rfl) (by rfl))⟩,
  ⟨16470, .support (SupportBatch35.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok49 (by rfl) (by rfl))⟩,
  ⟨16471, .support (SupportBatch35.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok49 (by rfl) (by rfl))⟩,
  ⟨16472, .support (SupportBatch35.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok49 (by rfl) (by rfl))⟩,
  ⟨16473, .support (SupportBatch35.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok49 (by rfl) (by rfl))⟩,
  ⟨16474, .support (SupportBatch36.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok0 (by rfl) (by rfl))⟩,
  ⟨16475, .support (SupportBatch36.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok0 (by rfl) (by rfl))⟩,
  ⟨16476, .support (SupportBatch36.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok0 (by rfl) (by rfl))⟩,
  ⟨16477, .support (SupportBatch36.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok0 (by rfl) (by rfl))⟩,
  ⟨16478, .support (SupportBatch36.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok1 (by rfl) (by rfl))⟩,
  ⟨16480, .support (SupportBatch36.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok1 (by rfl) (by rfl))⟩,
  ⟨16481, .support (SupportBatch36.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok1 (by rfl) (by rfl))⟩,
  ⟨16483, .support (SupportBatch36.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok1 (by rfl) (by rfl))⟩,
  ⟨16484, .support (SupportBatch36.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok2 (by rfl) (by rfl))⟩,
  ⟨16485, .support (SupportBatch36.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok2 (by rfl) (by rfl))⟩,
  ⟨16486, .support (SupportBatch36.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok2 (by rfl) (by rfl))⟩,
  ⟨16487, .support (SupportBatch36.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok2 (by rfl) (by rfl))⟩,
  ⟨16490, .support (SupportBatch36.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok3 (by rfl) (by rfl))⟩,
  ⟨16491, .support (SupportBatch36.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok3 (by rfl) (by rfl))⟩,
  ⟨16493, .support (SupportBatch36.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok3 (by rfl) (by rfl))⟩,
  ⟨16494, .support (SupportBatch36.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok3 (by rfl) (by rfl))⟩,
  ⟨16496, .support (SupportBatch36.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok4 (by rfl) (by rfl))⟩,
  ⟨16499, .support (SupportBatch36.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok4 (by rfl) (by rfl))⟩,
  ⟨16500, .support (SupportBatch36.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok4 (by rfl) (by rfl))⟩,
  ⟨16501, .support (SupportBatch36.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok4 (by rfl) (by rfl))⟩,
  ⟨16502, .support (SupportBatch36.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok5 (by rfl) (by rfl))⟩,
  ⟨16503, .support (SupportBatch36.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok5 (by rfl) (by rfl))⟩,
  ⟨16504, .support (SupportBatch36.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok5 (by rfl) (by rfl))⟩,
  ⟨16505, .support (SupportBatch36.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok5 (by rfl) (by rfl))⟩,
  ⟨16506, .support (SupportBatch36.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok6 (by rfl) (by rfl))⟩,
  ⟨16507, .support (SupportBatch36.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok6 (by rfl) (by rfl))⟩,
  ⟨16508, .support (SupportBatch36.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok6 (by rfl) (by rfl))⟩,
  ⟨16510, .support (SupportBatch36.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block114.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block114.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes114
