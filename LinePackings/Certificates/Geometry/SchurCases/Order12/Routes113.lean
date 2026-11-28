module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block113
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch26
public import LinePackings.Certificates.Cases.Order12.SupportBatch27

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes113
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7548, .support (SupportBatch26.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok49 (by rfl) (by rfl))⟩,
  ⟨7549, .support (SupportBatch27.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok0 (by rfl) (by rfl))⟩,
  ⟨7552, .support (SupportBatch27.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok0 (by rfl) (by rfl))⟩,
  ⟨7557, .support (SupportBatch27.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok0 (by rfl) (by rfl))⟩,
  ⟨7559, .support (SupportBatch27.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok0 (by rfl) (by rfl))⟩,
  ⟨7561, .support (SupportBatch27.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok1 (by rfl) (by rfl))⟩,
  ⟨7565, .support (SupportBatch27.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok1 (by rfl) (by rfl))⟩,
  ⟨7568, .support (SupportBatch27.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok1 (by rfl) (by rfl))⟩,
  ⟨7570, .support (SupportBatch27.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok1 (by rfl) (by rfl))⟩,
  ⟨7579, .support (SupportBatch27.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok2 (by rfl) (by rfl))⟩,
  ⟨7590, .support (SupportBatch27.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok2 (by rfl) (by rfl))⟩,
  ⟨7591, .support (SupportBatch27.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok2 (by rfl) (by rfl))⟩,
  ⟨7592, .support (SupportBatch27.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok2 (by rfl) (by rfl))⟩,
  ⟨7593, .support (SupportBatch27.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok3 (by rfl) (by rfl))⟩,
  ⟨7594, .support (SupportBatch27.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok3 (by rfl) (by rfl))⟩,
  ⟨7595, .support (SupportBatch27.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok3 (by rfl) (by rfl))⟩,
  ⟨7596, .support (SupportBatch27.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok3 (by rfl) (by rfl))⟩,
  ⟨7598, .support (SupportBatch27.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok4 (by rfl) (by rfl))⟩,
  ⟨7601, .support (SupportBatch27.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok4 (by rfl) (by rfl))⟩,
  ⟨7602, .support (SupportBatch27.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok4 (by rfl) (by rfl))⟩,
  ⟨7603, .support (SupportBatch27.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok4 (by rfl) (by rfl))⟩,
  ⟨7604, .support (SupportBatch27.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok5 (by rfl) (by rfl))⟩,
  ⟨7607, .support (SupportBatch27.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok5 (by rfl) (by rfl))⟩,
  ⟨7609, .support (SupportBatch27.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok5 (by rfl) (by rfl))⟩,
  ⟨7624, .support (SupportBatch27.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok7 (by rfl) (by rfl))⟩,
  ⟨7626, .support (SupportBatch27.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok7 (by rfl) (by rfl))⟩,
  ⟨7628, .support (SupportBatch27.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok8 (by rfl) (by rfl))⟩,
  ⟨7636, .support (SupportBatch27.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok8 (by rfl) (by rfl))⟩,
  ⟨7638, .support (SupportBatch27.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok9 (by rfl) (by rfl))⟩,
  ⟨7641, .support (SupportBatch27.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok9 (by rfl) (by rfl))⟩,
  ⟨7642, .support (SupportBatch27.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok10 (by rfl) (by rfl))⟩,
  ⟨7643, .support (SupportBatch27.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok10 (by rfl) (by rfl))⟩,
  ⟨7644, .support (SupportBatch27.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok10 (by rfl) (by rfl))⟩,
  ⟨7646, .support (SupportBatch27.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok10 (by rfl) (by rfl))⟩,
  ⟨7647, .support (SupportBatch27.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok11 (by rfl) (by rfl))⟩,
  ⟨7648, .support (SupportBatch27.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok11 (by rfl) (by rfl))⟩,
  ⟨7649, .support (SupportBatch27.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok11 (by rfl) (by rfl))⟩,
  ⟨7650, .support (SupportBatch27.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok11 (by rfl) (by rfl))⟩,
  ⟨7651, .support (SupportBatch27.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok12 (by rfl) (by rfl))⟩,
  ⟨7653, .support (SupportBatch27.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block113.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block113.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes113
