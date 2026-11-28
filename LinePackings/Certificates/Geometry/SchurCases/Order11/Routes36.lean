module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block36
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch12
public import LinePackings.Certificates.Cases.Order11.SupportBatch13

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes36
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨6554, .support (SupportBatch12.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok44 (by rfl) (by rfl))⟩,
  ⟨6556, .support (SupportBatch12.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok44 (by rfl) (by rfl))⟩,
  ⟨6557, .support (SupportBatch12.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok44 (by rfl) (by rfl))⟩,
  ⟨6558, .support (SupportBatch12.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok44 (by rfl) (by rfl))⟩,
  ⟨6559, .support (SupportBatch12.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok45 (by rfl) (by rfl))⟩,
  ⟨6560, .support (SupportBatch12.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok45 (by rfl) (by rfl))⟩,
  ⟨6561, .support (SupportBatch12.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok45 (by rfl) (by rfl))⟩,
  ⟨6563, .support (SupportBatch12.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok45 (by rfl) (by rfl))⟩,
  ⟨6564, .support (SupportBatch12.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok46 (by rfl) (by rfl))⟩,
  ⟨6565, .support (SupportBatch12.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok46 (by rfl) (by rfl))⟩,
  ⟨6567, .support (SupportBatch12.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok46 (by rfl) (by rfl))⟩,
  ⟨6568, .support (SupportBatch12.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok46 (by rfl) (by rfl))⟩,
  ⟨6570, .support (SupportBatch12.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok47 (by rfl) (by rfl))⟩,
  ⟨6578, .support (SupportBatch12.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok47 (by rfl) (by rfl))⟩,
  ⟨6580, .support (SupportBatch12.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok47 (by rfl) (by rfl))⟩,
  ⟨6582, .support (SupportBatch12.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch12.ok47 (by rfl) (by rfl))⟩,
  ⟨6584, .support (SupportBatch12.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok48 (by rfl) (by rfl))⟩,
  ⟨6585, .support (SupportBatch12.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok48 (by rfl) (by rfl))⟩,
  ⟨6586, .support (SupportBatch12.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok48 (by rfl) (by rfl))⟩,
  ⟨6589, .support (SupportBatch12.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch12.ok49 (by rfl) (by rfl))⟩,
  ⟨6591, .support (SupportBatch12.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch12.ok49 (by rfl) (by rfl))⟩,
  ⟨6596, .support (SupportBatch12.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch12.ok49 (by rfl) (by rfl))⟩,
  ⟨6597, .support (SupportBatch13.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok0 (by rfl) (by rfl))⟩,
  ⟨6600, .support (SupportBatch13.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok0 (by rfl) (by rfl))⟩,
  ⟨6605, .support (SupportBatch13.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok0 (by rfl) (by rfl))⟩,
  ⟨6606, .support (SupportBatch13.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok1 (by rfl) (by rfl))⟩,
  ⟨6607, .support (SupportBatch13.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok1 (by rfl) (by rfl))⟩,
  ⟨6610, .support (SupportBatch13.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok1 (by rfl) (by rfl))⟩,
  ⟨6611, .support (SupportBatch13.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok1 (by rfl) (by rfl))⟩,
  ⟨6613, .support (SupportBatch13.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok2 (by rfl) (by rfl))⟩,
  ⟨6616, .support (SupportBatch13.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok2 (by rfl) (by rfl))⟩,
  ⟨6617, .support (SupportBatch13.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok2 (by rfl) (by rfl))⟩,
  ⟨6618, .support (SupportBatch13.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok2 (by rfl) (by rfl))⟩,
  ⟨6619, .support (SupportBatch13.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok3 (by rfl) (by rfl))⟩,
  ⟨6620, .support (SupportBatch13.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok3 (by rfl) (by rfl))⟩,
  ⟨6622, .support (SupportBatch13.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok3 (by rfl) (by rfl))⟩,
  ⟨6625, .support (SupportBatch13.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok3 (by rfl) (by rfl))⟩,
  ⟨6626, .support (SupportBatch13.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok4 (by rfl) (by rfl))⟩,
  ⟨6627, .support (SupportBatch13.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok4 (by rfl) (by rfl))⟩,
  ⟨6628, .support (SupportBatch13.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok4 (by rfl) (by rfl))⟩,
  ⟨6630, .support (SupportBatch13.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok4 (by rfl) (by rfl))⟩,
  ⟨6632, .support (SupportBatch13.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok5 (by rfl) (by rfl))⟩,
  ⟨6633, .support (SupportBatch13.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok5 (by rfl) (by rfl))⟩,
  ⟨6645, .support (SupportBatch13.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok5 (by rfl) (by rfl))⟩,
  ⟨6647, .support (SupportBatch13.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok5 (by rfl) (by rfl))⟩,
  ⟨6648, .support (SupportBatch13.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok6 (by rfl) (by rfl))⟩,
  ⟨6650, .support (SupportBatch13.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok6 (by rfl) (by rfl))⟩,
  ⟨6652, .support (SupportBatch13.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok6 (by rfl) (by rfl))⟩,
  ⟨6654, .support (SupportBatch13.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok6 (by rfl) (by rfl))⟩,
  ⟨6739, .support (SupportBatch13.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block36.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block36.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes36
