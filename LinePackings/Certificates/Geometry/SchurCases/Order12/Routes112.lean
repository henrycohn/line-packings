module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block112
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch26

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes112
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7501, .support (SupportBatch26.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok39 (by rfl) (by rfl))⟩,
  ⟨7502, .support (SupportBatch26.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok40 (by rfl) (by rfl))⟩,
  ⟨7504, .support (SupportBatch26.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok40 (by rfl) (by rfl))⟩,
  ⟨7505, .support (SupportBatch26.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok40 (by rfl) (by rfl))⟩,
  ⟨7506, .support (SupportBatch26.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok40 (by rfl) (by rfl))⟩,
  ⟨7507, .support (SupportBatch26.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok41 (by rfl) (by rfl))⟩,
  ⟨7508, .support (SupportBatch26.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok41 (by rfl) (by rfl))⟩,
  ⟨7509, .support (SupportBatch26.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok41 (by rfl) (by rfl))⟩,
  ⟨7510, .support (SupportBatch26.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok41 (by rfl) (by rfl))⟩,
  ⟨7511, .support (SupportBatch26.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok42 (by rfl) (by rfl))⟩,
  ⟨7512, .support (SupportBatch26.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok42 (by rfl) (by rfl))⟩,
  ⟨7513, .support (SupportBatch26.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok42 (by rfl) (by rfl))⟩,
  ⟨7514, .support (SupportBatch26.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok42 (by rfl) (by rfl))⟩,
  ⟨7516, .support (SupportBatch26.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok43 (by rfl) (by rfl))⟩,
  ⟨7517, .support (SupportBatch26.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok43 (by rfl) (by rfl))⟩,
  ⟨7518, .support (SupportBatch26.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok43 (by rfl) (by rfl))⟩,
  ⟨7520, .support (SupportBatch26.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok43 (by rfl) (by rfl))⟩,
  ⟨7521, .support (SupportBatch26.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok44 (by rfl) (by rfl))⟩,
  ⟨7522, .support (SupportBatch26.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok44 (by rfl) (by rfl))⟩,
  ⟨7523, .support (SupportBatch26.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok44 (by rfl) (by rfl))⟩,
  ⟨7524, .support (SupportBatch26.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok44 (by rfl) (by rfl))⟩,
  ⟨7525, .support (SupportBatch26.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok45 (by rfl) (by rfl))⟩,
  ⟨7526, .support (SupportBatch26.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok45 (by rfl) (by rfl))⟩,
  ⟨7527, .support (SupportBatch26.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok45 (by rfl) (by rfl))⟩,
  ⟨7528, .support (SupportBatch26.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok45 (by rfl) (by rfl))⟩,
  ⟨7529, .support (SupportBatch26.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok46 (by rfl) (by rfl))⟩,
  ⟨7531, .support (SupportBatch26.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok46 (by rfl) (by rfl))⟩,
  ⟨7533, .support (SupportBatch26.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok46 (by rfl) (by rfl))⟩,
  ⟨7535, .support (SupportBatch26.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok46 (by rfl) (by rfl))⟩,
  ⟨7536, .support (SupportBatch26.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok47 (by rfl) (by rfl))⟩,
  ⟨7537, .support (SupportBatch26.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok47 (by rfl) (by rfl))⟩,
  ⟨7538, .support (SupportBatch26.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok47 (by rfl) (by rfl))⟩,
  ⟨7539, .support (SupportBatch26.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok47 (by rfl) (by rfl))⟩,
  ⟨7540, .support (SupportBatch26.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok48 (by rfl) (by rfl))⟩,
  ⟨7541, .support (SupportBatch26.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok48 (by rfl) (by rfl))⟩,
  ⟨7542, .support (SupportBatch26.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok48 (by rfl) (by rfl))⟩,
  ⟨7543, .support (SupportBatch26.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok48 (by rfl) (by rfl))⟩,
  ⟨7544, .support (SupportBatch26.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok49 (by rfl) (by rfl))⟩,
  ⟨7545, .support (SupportBatch26.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok49 (by rfl) (by rfl))⟩,
  ⟨7547, .support (SupportBatch26.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block112.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block112.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes112
