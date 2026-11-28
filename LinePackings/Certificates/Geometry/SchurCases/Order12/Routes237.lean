module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block237
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch49
public import LinePackings.Certificates.Cases.Order12.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes237
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13409, .support (SupportBatch49.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok43 (by rfl) (by rfl))⟩,
  ⟨13413, .support (SupportBatch49.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok44 (by rfl) (by rfl))⟩,
  ⟨13414, .support (SupportBatch49.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok44 (by rfl) (by rfl))⟩,
  ⟨13416, .support (SupportBatch49.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok44 (by rfl) (by rfl))⟩,
  ⟨13417, .support (SupportBatch49.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok44 (by rfl) (by rfl))⟩,
  ⟨13418, .support (SupportBatch49.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok45 (by rfl) (by rfl))⟩,
  ⟨13423, .support (SupportBatch49.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok45 (by rfl) (by rfl))⟩,
  ⟨13424, .support (SupportBatch49.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok45 (by rfl) (by rfl))⟩,
  ⟨13426, .support (SupportBatch49.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok45 (by rfl) (by rfl))⟩,
  ⟨13430, .support (SupportBatch49.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok46 (by rfl) (by rfl))⟩,
  ⟨13432, .support (SupportBatch49.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok46 (by rfl) (by rfl))⟩,
  ⟨13433, .support (SupportBatch49.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok46 (by rfl) (by rfl))⟩,
  ⟨13434, .support (SupportBatch49.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok46 (by rfl) (by rfl))⟩,
  ⟨13435, .support (SupportBatch49.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok47 (by rfl) (by rfl))⟩,
  ⟨13436, .support (SupportBatch49.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok47 (by rfl) (by rfl))⟩,
  ⟨13437, .support (SupportBatch49.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok47 (by rfl) (by rfl))⟩,
  ⟨13439, .support (SupportBatch49.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok47 (by rfl) (by rfl))⟩,
  ⟨13440, .support (SupportBatch49.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok48 (by rfl) (by rfl))⟩,
  ⟨13441, .support (SupportBatch49.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok48 (by rfl) (by rfl))⟩,
  ⟨13445, .support (SupportBatch49.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok48 (by rfl) (by rfl))⟩,
  ⟨13447, .support (SupportBatch49.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok48 (by rfl) (by rfl))⟩,
  ⟨13449, .support (SupportBatch49.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok49 (by rfl) (by rfl))⟩,
  ⟨13450, .support (SupportBatch49.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok49 (by rfl) (by rfl))⟩,
  ⟨13451, .support (SupportBatch49.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok49 (by rfl) (by rfl))⟩,
  ⟨13452, .support (SupportBatch49.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok49 (by rfl) (by rfl))⟩,
  ⟨13453, .support (SupportBatch50.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok0 (by rfl) (by rfl))⟩,
  ⟨13454, .support (SupportBatch50.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok0 (by rfl) (by rfl))⟩,
  ⟨13455, .support (SupportBatch50.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok0 (by rfl) (by rfl))⟩,
  ⟨13457, .support (SupportBatch50.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok0 (by rfl) (by rfl))⟩,
  ⟨13458, .support (SupportBatch50.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok1 (by rfl) (by rfl))⟩,
  ⟨13459, .support (SupportBatch50.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok1 (by rfl) (by rfl))⟩,
  ⟨13460, .support (SupportBatch50.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok1 (by rfl) (by rfl))⟩,
  ⟨13462, .support (SupportBatch50.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok1 (by rfl) (by rfl))⟩,
  ⟨13463, .support (SupportBatch50.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok2 (by rfl) (by rfl))⟩,
  ⟨13464, .support (SupportBatch50.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok2 (by rfl) (by rfl))⟩,
  ⟨13465, .support (SupportBatch50.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok2 (by rfl) (by rfl))⟩,
  ⟨13466, .support (SupportBatch50.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok2 (by rfl) (by rfl))⟩,
  ⟨13468, .support (SupportBatch50.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok3 (by rfl) (by rfl))⟩,
  ⟨13469, .support (SupportBatch50.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok3 (by rfl) (by rfl))⟩,
  ⟨13470, .support (SupportBatch50.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok3 (by rfl) (by rfl))⟩,
  ⟨13471, .support (SupportBatch50.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok3 (by rfl) (by rfl))⟩,
  ⟨13472, .support (SupportBatch50.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok4 (by rfl) (by rfl))⟩,
  ⟨13473, .support (SupportBatch50.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok4 (by rfl) (by rfl))⟩,
  ⟨13474, .support (SupportBatch50.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok4 (by rfl) (by rfl))⟩,
  ⟨13475, .support (SupportBatch50.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok4 (by rfl) (by rfl))⟩,
  ⟨13476, .support (SupportBatch50.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok5 (by rfl) (by rfl))⟩,
  ⟨13477, .support (SupportBatch50.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block237.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block237.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes237
