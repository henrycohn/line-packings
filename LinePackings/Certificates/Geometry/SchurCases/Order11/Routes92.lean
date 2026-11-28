module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block92
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch29
public import LinePackings.Certificates.Cases.Order11.SupportBatch30

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes92
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨14378, .support (SupportBatch29.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok48 (by rfl) (by rfl))⟩,
  ⟨14379, .support (SupportBatch29.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok48 (by rfl) (by rfl))⟩,
  ⟨14381, .support (SupportBatch29.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok48 (by rfl) (by rfl))⟩,
  ⟨14382, .support (SupportBatch29.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok49 (by rfl) (by rfl))⟩,
  ⟨14383, .support (SupportBatch29.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok49 (by rfl) (by rfl))⟩,
  ⟨14384, .support (SupportBatch29.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok49 (by rfl) (by rfl))⟩,
  ⟨14386, .positive (stress1Chunk_sound StressBatch2.ok2 14386 (by decide))⟩,
  ⟨14387, .support (SupportBatch29.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok49 (by rfl) (by rfl))⟩,
  ⟨14389, .support (SupportBatch30.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok0 (by rfl) (by rfl))⟩,
  ⟨14390, .support (SupportBatch30.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok0 (by rfl) (by rfl))⟩,
  ⟨14391, .support (SupportBatch30.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok0 (by rfl) (by rfl))⟩,
  ⟨14397, .support (SupportBatch30.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok0 (by rfl) (by rfl))⟩,
  ⟨14398, .support (SupportBatch30.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok1 (by rfl) (by rfl))⟩,
  ⟨14399, .support (SupportBatch30.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok1 (by rfl) (by rfl))⟩,
  ⟨14401, .support (SupportBatch30.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok1 (by rfl) (by rfl))⟩,
  ⟨14402, .support (SupportBatch30.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok1 (by rfl) (by rfl))⟩,
  ⟨14403, .support (SupportBatch30.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok2 (by rfl) (by rfl))⟩,
  ⟨14404, .support (SupportBatch30.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok2 (by rfl) (by rfl))⟩,
  ⟨14405, .support (SupportBatch30.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok2 (by rfl) (by rfl))⟩,
  ⟨14406, .support (SupportBatch30.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok2 (by rfl) (by rfl))⟩,
  ⟨14408, .support (SupportBatch30.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok3 (by rfl) (by rfl))⟩,
  ⟨14410, .support (SupportBatch30.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok3 (by rfl) (by rfl))⟩,
  ⟨14412, .support (SupportBatch30.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok3 (by rfl) (by rfl))⟩,
  ⟨14416, .support (SupportBatch30.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok3 (by rfl) (by rfl))⟩,
  ⟨14417, .support (SupportBatch30.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok4 (by rfl) (by rfl))⟩,
  ⟨14419, .support (SupportBatch30.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok4 (by rfl) (by rfl))⟩,
  ⟨14421, .support (SupportBatch30.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok4 (by rfl) (by rfl))⟩,
  ⟨14422, .support (SupportBatch30.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok4 (by rfl) (by rfl))⟩,
  ⟨14423, .support (SupportBatch30.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok5 (by rfl) (by rfl))⟩,
  ⟨14424, .support (SupportBatch30.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok5 (by rfl) (by rfl))⟩,
  ⟨14425, .support (SupportBatch30.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok5 (by rfl) (by rfl))⟩,
  ⟨14426, .support (SupportBatch30.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok5 (by rfl) (by rfl))⟩,
  ⟨14431, .support (SupportBatch30.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok6 (by rfl) (by rfl))⟩,
  ⟨14432, .support (SupportBatch30.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok6 (by rfl) (by rfl))⟩,
  ⟨14433, .support (SupportBatch30.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok6 (by rfl) (by rfl))⟩,
  ⟨14436, .support (SupportBatch30.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok7 (by rfl) (by rfl))⟩,
  ⟨14437, .support (SupportBatch30.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok7 (by rfl) (by rfl))⟩,
  ⟨14441, .support (SupportBatch30.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok7 (by rfl) (by rfl))⟩,
  ⟨14444, .support (SupportBatch30.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok7 (by rfl) (by rfl))⟩,
  ⟨14579, .support (SupportBatch30.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok8 (by rfl) (by rfl))⟩,
  ⟨14580, .support (SupportBatch30.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok8 (by rfl) (by rfl))⟩,
  ⟨14581, .support (SupportBatch30.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok8 (by rfl) (by rfl))⟩,
  ⟨14582, .support (SupportBatch30.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok9 (by rfl) (by rfl))⟩,
  ⟨14584, .positive (stress1Chunk_sound StressBatch2.ok2 14584 (by decide))⟩,
  ⟨14585, .support (SupportBatch30.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok9 (by rfl) (by rfl))⟩,
  ⟨14586, .support (SupportBatch30.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok9 (by rfl) (by rfl))⟩,
  ⟨14588, .support (SupportBatch30.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok10 (by rfl) (by rfl))⟩,
  ⟨14590, .support (SupportBatch30.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok10 (by rfl) (by rfl))⟩,
  ⟨14591, .support (SupportBatch30.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok10 (by rfl) (by rfl))⟩,
  ⟨14595, .support (SupportBatch30.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block92.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block92.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes92
