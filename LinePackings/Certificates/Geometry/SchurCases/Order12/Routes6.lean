module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block6
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes6
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨504, .support (SupportBatch1.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok42 (by rfl) (by rfl))⟩,
  ⟨505, .support (SupportBatch1.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok42 (by rfl) (by rfl))⟩,
  ⟨507, .support (SupportBatch1.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok42 (by rfl) (by rfl))⟩,
  ⟨508, .support (SupportBatch1.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok43 (by rfl) (by rfl))⟩,
  ⟨509, .support (SupportBatch1.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok43 (by rfl) (by rfl))⟩,
  ⟨511, .support (SupportBatch1.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok43 (by rfl) (by rfl))⟩,
  ⟨512, .support (SupportBatch1.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok43 (by rfl) (by rfl))⟩,
  ⟨513, .support (SupportBatch1.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok44 (by rfl) (by rfl))⟩,
  ⟨514, .support (SupportBatch1.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok44 (by rfl) (by rfl))⟩,
  ⟨515, .support (SupportBatch1.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok44 (by rfl) (by rfl))⟩,
  ⟨516, .support (SupportBatch1.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok44 (by rfl) (by rfl))⟩,
  ⟨517, .support (SupportBatch1.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok45 (by rfl) (by rfl))⟩,
  ⟨518, .support (SupportBatch1.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok45 (by rfl) (by rfl))⟩,
  ⟨519, .support (SupportBatch1.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok45 (by rfl) (by rfl))⟩,
  ⟨520, .support (SupportBatch1.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok45 (by rfl) (by rfl))⟩,
  ⟨521, .support (SupportBatch1.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok46 (by rfl) (by rfl))⟩,
  ⟨522, .support (SupportBatch1.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok46 (by rfl) (by rfl))⟩,
  ⟨523, .support (SupportBatch1.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok46 (by rfl) (by rfl))⟩,
  ⟨525, .support (SupportBatch1.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok46 (by rfl) (by rfl))⟩,
  ⟨526, .support (SupportBatch1.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok47 (by rfl) (by rfl))⟩,
  ⟨527, .support (SupportBatch1.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok47 (by rfl) (by rfl))⟩,
  ⟨529, .support (SupportBatch1.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok47 (by rfl) (by rfl))⟩,
  ⟨530, .support (SupportBatch1.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok48 (by rfl) (by rfl))⟩,
  ⟨531, .support (SupportBatch1.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok48 (by rfl) (by rfl))⟩,
  ⟨533, .support (SupportBatch1.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok48 (by rfl) (by rfl))⟩,
  ⟨534, .support (SupportBatch1.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok48 (by rfl) (by rfl))⟩,
  ⟨535, .support (SupportBatch1.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok49 (by rfl) (by rfl))⟩,
  ⟨536, .support (SupportBatch1.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok49 (by rfl) (by rfl))⟩,
  ⟨537, .support (SupportBatch1.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok49 (by rfl) (by rfl))⟩,
  ⟨538, .support (SupportBatch1.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok49 (by rfl) (by rfl))⟩,
  ⟨539, .support (SupportBatch2.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok0 (by rfl) (by rfl))⟩,
  ⟨540, .support (SupportBatch2.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok0 (by rfl) (by rfl))⟩,
  ⟨543, .support (SupportBatch2.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok0 (by rfl) (by rfl))⟩,
  ⟨544, .support (SupportBatch2.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok0 (by rfl) (by rfl))⟩,
  ⟨545, .support (SupportBatch2.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok1 (by rfl) (by rfl))⟩,
  ⟨548, .support (SupportBatch2.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok1 (by rfl) (by rfl))⟩,
  ⟨549, .support (SupportBatch2.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok1 (by rfl) (by rfl))⟩,
  ⟨550, .support (SupportBatch2.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok1 (by rfl) (by rfl))⟩,
  ⟨551, .support (SupportBatch2.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok2 (by rfl) (by rfl))⟩,
  ⟨552, .support (SupportBatch2.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok2 (by rfl) (by rfl))⟩,
  ⟨553, .positive (stress1Chunk_sound StressBatch0.ok5 553 (by decide))⟩,
  ⟨554, .support (SupportBatch2.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok2 (by rfl) (by rfl))⟩,
  ⟨555, .support (SupportBatch2.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok2 (by rfl) (by rfl))⟩,
  ⟨556, .support (SupportBatch2.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok3 (by rfl) (by rfl))⟩,
  ⟨557, .support (SupportBatch2.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok3 (by rfl) (by rfl))⟩,
  ⟨558, .support (SupportBatch2.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok3 (by rfl) (by rfl))⟩,
  ⟨559, .support (SupportBatch2.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok3 (by rfl) (by rfl))⟩,
  ⟨560, .support (SupportBatch2.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok4 (by rfl) (by rfl))⟩,
  ⟨561, .support (SupportBatch2.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok4 (by rfl) (by rfl))⟩,
  ⟨562, .support (SupportBatch2.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok4 (by rfl) (by rfl))⟩,
  ⟨563, .support (SupportBatch2.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok4 (by rfl) (by rfl))⟩,
  ⟨564, .support (SupportBatch2.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok5 (by rfl) (by rfl))⟩,
  ⟨565, .support (SupportBatch2.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok5 (by rfl) (by rfl))⟩,
  ⟨566, .support (SupportBatch2.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok5 (by rfl) (by rfl))⟩,
  ⟨567, .support (SupportBatch2.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok5 (by rfl) (by rfl))⟩,
  ⟨568, .support (SupportBatch2.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok6 (by rfl) (by rfl))⟩,
  ⟨569, .support (SupportBatch2.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok6 (by rfl) (by rfl))⟩,
  ⟨570, .support (SupportBatch2.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok6 (by rfl) (by rfl))⟩,
  ⟨571, .support (SupportBatch2.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok6 (by rfl) (by rfl))⟩,
  ⟨572, .support (SupportBatch2.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok7 (by rfl) (by rfl))⟩,
  ⟨573, .support (SupportBatch2.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block6.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block6.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes6
