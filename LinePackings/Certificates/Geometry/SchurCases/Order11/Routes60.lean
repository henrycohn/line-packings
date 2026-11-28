module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block60
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch20

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes60
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10474, .support (SupportBatch20.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok13 (by rfl) (by rfl))⟩,
  ⟨10477, .support (SupportBatch20.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok13 (by rfl) (by rfl))⟩,
  ⟨10478, .support (SupportBatch20.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok13 (by rfl) (by rfl))⟩,
  ⟨10479, .support (SupportBatch20.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok13 (by rfl) (by rfl))⟩,
  ⟨10481, .support (SupportBatch20.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok14 (by rfl) (by rfl))⟩,
  ⟨10482, .support (SupportBatch20.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok14 (by rfl) (by rfl))⟩,
  ⟨10483, .support (SupportBatch20.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok14 (by rfl) (by rfl))⟩,
  ⟨10484, .support (SupportBatch20.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok14 (by rfl) (by rfl))⟩,
  ⟨10485, .support (SupportBatch20.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok15 (by rfl) (by rfl))⟩,
  ⟨10486, .support (SupportBatch20.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok15 (by rfl) (by rfl))⟩,
  ⟨10487, .support (SupportBatch20.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok15 (by rfl) (by rfl))⟩,
  ⟨10489, .support (SupportBatch20.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok15 (by rfl) (by rfl))⟩,
  ⟨10491, .support (SupportBatch20.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok16 (by rfl) (by rfl))⟩,
  ⟨10492, .support (SupportBatch20.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok16 (by rfl) (by rfl))⟩,
  ⟨10494, .support (SupportBatch20.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok16 (by rfl) (by rfl))⟩,
  ⟨10495, .support (SupportBatch20.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok16 (by rfl) (by rfl))⟩,
  ⟨10499, .support (SupportBatch20.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok17 (by rfl) (by rfl))⟩,
  ⟨10500, .support (SupportBatch20.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok17 (by rfl) (by rfl))⟩,
  ⟨10503, .support (SupportBatch20.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok17 (by rfl) (by rfl))⟩,
  ⟨10505, .support (SupportBatch20.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok17 (by rfl) (by rfl))⟩,
  ⟨10506, .support (SupportBatch20.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok18 (by rfl) (by rfl))⟩,
  ⟨10507, .positive (stress1Chunk_sound StressBatch1.ok9 10507 (by decide))⟩,
  ⟨10508, .support (SupportBatch20.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok18 (by rfl) (by rfl))⟩,
  ⟨10509, .support (SupportBatch20.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok18 (by rfl) (by rfl))⟩,
  ⟨10510, .support (SupportBatch20.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok18 (by rfl) (by rfl))⟩,
  ⟨10516, .support (SupportBatch20.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok19 (by rfl) (by rfl))⟩,
  ⟨10518, .support (SupportBatch20.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok19 (by rfl) (by rfl))⟩,
  ⟨10528, .support (SupportBatch20.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok19 (by rfl) (by rfl))⟩,
  ⟨10531, .support (SupportBatch20.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok20 (by rfl) (by rfl))⟩,
  ⟨10532, .support (SupportBatch20.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok20 (by rfl) (by rfl))⟩,
  ⟨10533, .support (SupportBatch20.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok20 (by rfl) (by rfl))⟩,
  ⟨10534, .support (SupportBatch20.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok20 (by rfl) (by rfl))⟩,
  ⟨10535, .support (SupportBatch20.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok21 (by rfl) (by rfl))⟩,
  ⟨10537, .support (SupportBatch20.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok21 (by rfl) (by rfl))⟩,
  ⟨10538, .support (SupportBatch20.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok21 (by rfl) (by rfl))⟩,
  ⟨10540, .support (SupportBatch20.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok21 (by rfl) (by rfl))⟩,
  ⟨10543, .support (SupportBatch20.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok22 (by rfl) (by rfl))⟩,
  ⟨10544, .support (SupportBatch20.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok22 (by rfl) (by rfl))⟩,
  ⟨10546, .support (SupportBatch20.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok22 (by rfl) (by rfl))⟩,
  ⟨10550, .support (SupportBatch20.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok22 (by rfl) (by rfl))⟩,
  ⟨10553, .support (SupportBatch20.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok23 (by rfl) (by rfl))⟩,
  ⟨10555, .support (SupportBatch20.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok23 (by rfl) (by rfl))⟩,
  ⟨10561, .support (SupportBatch20.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok23 (by rfl) (by rfl))⟩,
  ⟨10564, .support (SupportBatch20.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok23 (by rfl) (by rfl))⟩,
  ⟨10565, .support (SupportBatch20.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok24 (by rfl) (by rfl))⟩,
  ⟨10568, .support (SupportBatch20.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok24 (by rfl) (by rfl))⟩,
  ⟨10569, .support (SupportBatch20.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok24 (by rfl) (by rfl))⟩,
  ⟨10570, .support (SupportBatch20.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok24 (by rfl) (by rfl))⟩,
  ⟨10571, .support (SupportBatch20.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok25 (by rfl) (by rfl))⟩,
  ⟨10572, .support (SupportBatch20.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok25 (by rfl) (by rfl))⟩,
  ⟨10578, .support (SupportBatch20.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok25 (by rfl) (by rfl))⟩,
  ⟨10584, .support (SupportBatch20.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok25 (by rfl) (by rfl))⟩,
  ⟨10588, .support (SupportBatch20.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok26 (by rfl) (by rfl))⟩,
  ⟨10590, .support (SupportBatch20.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok26 (by rfl) (by rfl))⟩,
  ⟨10591, .support (SupportBatch20.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok27 (by rfl) (by rfl))⟩,
  ⟨10592, .support (SupportBatch20.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok27 (by rfl) (by rfl))⟩,
  ⟨10593, .support (SupportBatch20.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok27 (by rfl) (by rfl))⟩,
  ⟨10595, .support (SupportBatch20.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok28 (by rfl) (by rfl))⟩,
  ⟨10596, .support (SupportBatch20.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok28 (by rfl) (by rfl))⟩,
  ⟨10606, .support (SupportBatch20.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok29 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block60.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block60.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes60
