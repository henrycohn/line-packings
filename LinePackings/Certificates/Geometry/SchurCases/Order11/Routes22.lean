module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block22
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes22
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4100, .support (SupportBatch8.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨4101, .support (SupportBatch8.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok22 (by rfl) (by rfl))⟩,
  ⟨4103, .support (SupportBatch8.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok22 (by rfl) (by rfl))⟩,
  ⟨4104, .positive (stress1Chunk_sound StressBatch1.ok1 4104 (by decide))⟩,
  ⟨4109, .support (SupportBatch8.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok22 (by rfl) (by rfl))⟩,
  ⟨4110, .positive (stress1Chunk_sound StressBatch1.ok1 4110 (by decide))⟩,
  ⟨4111, .support (SupportBatch8.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨4112, .support (SupportBatch8.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨4115, .support (SupportBatch8.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨4116, .support (SupportBatch8.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨4117, .support (SupportBatch8.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨4118, .support (SupportBatch8.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨4119, .support (SupportBatch8.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨4121, .positive (stress1Chunk_sound StressBatch1.ok1 4121 (by decide))⟩,
  ⟨4122, .support (SupportBatch8.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨4123, .support (SupportBatch8.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨4124, .support (SupportBatch8.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨4125, .support (SupportBatch8.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨4126, .support (SupportBatch8.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨4129, .support (SupportBatch8.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨4130, .support (SupportBatch8.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨4132, .support (SupportBatch8.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨4133, .support (SupportBatch8.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨4134, .support (SupportBatch8.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨4135, .support (SupportBatch8.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨4136, .support (SupportBatch8.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨4138, .support (SupportBatch8.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨4139, .support (SupportBatch8.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨4140, .support (SupportBatch8.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨4141, .support (SupportBatch8.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨4142, .support (SupportBatch8.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨4143, .support (SupportBatch8.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨4144, .support (SupportBatch8.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok29 (by rfl) (by rfl))⟩,
  ⟨4145, .support (SupportBatch8.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨4146, .support (SupportBatch8.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨4147, .support (SupportBatch8.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨4148, .support (SupportBatch8.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok30 (by rfl) (by rfl))⟩,
  ⟨4149, .support (SupportBatch8.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨4150, .support (SupportBatch8.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨4151, .support (SupportBatch8.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨4152, .support (SupportBatch8.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok31 (by rfl) (by rfl))⟩,
  ⟨4153, .support (SupportBatch8.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨4154, .support (SupportBatch8.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨4155, .support (SupportBatch8.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨4156, .support (SupportBatch8.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok32 (by rfl) (by rfl))⟩,
  ⟨4157, .support (SupportBatch8.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨4158, .support (SupportBatch8.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨4159, .support (SupportBatch8.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨4160, .support (SupportBatch8.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok33 (by rfl) (by rfl))⟩,
  ⟨4161, .support (SupportBatch8.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨4162, .support (SupportBatch8.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨4163, .support (SupportBatch8.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨4164, .support (SupportBatch8.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok34 (by rfl) (by rfl))⟩,
  ⟨4165, .support (SupportBatch8.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨4166, .support (SupportBatch8.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨4167, .support (SupportBatch8.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨4168, .support (SupportBatch8.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok35 (by rfl) (by rfl))⟩,
  ⟨4169, .support (SupportBatch8.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨4170, .support (SupportBatch8.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨4171, .support (SupportBatch8.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨4172, .support (SupportBatch8.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok36 (by rfl) (by rfl))⟩,
  ⟨4173, .support (SupportBatch8.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨4175, .support (SupportBatch8.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨4176, .support (SupportBatch8.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block22.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block22.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes22
