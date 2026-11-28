module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block23
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch8
public import LinePackings.Certificates.Cases.Order11.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes23
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4177, .support (SupportBatch8.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok37 (by rfl) (by rfl))⟩,
  ⟨4178, .support (SupportBatch8.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨4179, .support (SupportBatch8.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨4180, .support (SupportBatch8.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨4181, .support (SupportBatch8.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok38 (by rfl) (by rfl))⟩,
  ⟨4182, .support (SupportBatch8.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨4184, .support (SupportBatch8.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨4185, .support (SupportBatch8.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨4187, .support (SupportBatch8.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok39 (by rfl) (by rfl))⟩,
  ⟨4189, .support (SupportBatch8.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨4190, .support (SupportBatch8.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨4193, .support (SupportBatch8.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨4194, .support (SupportBatch8.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok40 (by rfl) (by rfl))⟩,
  ⟨4195, .support (SupportBatch8.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨4196, .support (SupportBatch8.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨4197, .support (SupportBatch8.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨4198, .support (SupportBatch8.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok41 (by rfl) (by rfl))⟩,
  ⟨4199, .support (SupportBatch8.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨4200, .support (SupportBatch8.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨4201, .support (SupportBatch8.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨4202, .support (SupportBatch8.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok42 (by rfl) (by rfl))⟩,
  ⟨4203, .support (SupportBatch8.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨4204, .support (SupportBatch8.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨4205, .support (SupportBatch8.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨4206, .support (SupportBatch8.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok43 (by rfl) (by rfl))⟩,
  ⟨4207, .support (SupportBatch8.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨4208, .support (SupportBatch8.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨4209, .support (SupportBatch8.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨4210, .support (SupportBatch8.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok44 (by rfl) (by rfl))⟩,
  ⟨4212, .support (SupportBatch8.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨4213, .support (SupportBatch8.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨4214, .support (SupportBatch8.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨4215, .support (SupportBatch8.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok45 (by rfl) (by rfl))⟩,
  ⟨4217, .support (SupportBatch8.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨4218, .support (SupportBatch8.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨4219, .support (SupportBatch8.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨4220, .support (SupportBatch8.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok46 (by rfl) (by rfl))⟩,
  ⟨4221, .support (SupportBatch8.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨4222, .support (SupportBatch8.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨4223, .support (SupportBatch8.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨4224, .support (SupportBatch8.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok47 (by rfl) (by rfl))⟩,
  ⟨4225, .support (SupportBatch8.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨4226, .support (SupportBatch8.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨4227, .support (SupportBatch8.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨4228, .support (SupportBatch8.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok48 (by rfl) (by rfl))⟩,
  ⟨4229, .support (SupportBatch8.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨4231, .support (SupportBatch8.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨4232, .support (SupportBatch8.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨4233, .support (SupportBatch8.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok49 (by rfl) (by rfl))⟩,
  ⟨4234, .support (SupportBatch9.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨4235, .support (SupportBatch9.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨4236, .support (SupportBatch9.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨4237, .support (SupportBatch9.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok0 (by rfl) (by rfl))⟩,
  ⟨4238, .support (SupportBatch9.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨4239, .support (SupportBatch9.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨4240, .support (SupportBatch9.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨4241, .support (SupportBatch9.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok1 (by rfl) (by rfl))⟩,
  ⟨4242, .support (SupportBatch9.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok2 (by rfl) (by rfl))⟩,
  ⟨4243, .support (SupportBatch9.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block23.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block23.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes23
