module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block20
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch7
public import LinePackings.Certificates.Cases.Order11.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes20
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨3899, .support (SupportBatch7.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨3900, .support (SupportBatch7.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨3901, .support (SupportBatch7.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨3902, .support (SupportBatch7.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨3903, .support (SupportBatch7.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨3904, .support (SupportBatch7.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨3905, .support (SupportBatch7.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨3906, .support (SupportBatch7.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨3907, .support (SupportBatch7.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨3908, .support (SupportBatch7.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨3909, .support (SupportBatch7.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨3910, .support (SupportBatch7.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨3911, .support (SupportBatch7.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨3912, .support (SupportBatch7.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨3913, .support (SupportBatch7.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨3914, .support (SupportBatch7.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨3919, .support (SupportBatch7.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨3920, .support (SupportBatch7.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨3921, .support (SupportBatch7.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨3922, .support (SupportBatch7.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨3923, .support (SupportBatch7.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨3924, .support (SupportBatch7.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨3930, .support (SupportBatch7.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨3931, .support (SupportBatch7.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨3935, .support (SupportBatch7.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨3939, .support (SupportBatch7.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨3941, .support (SupportBatch7.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨3942, .support (SupportBatch7.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨3943, .support (SupportBatch7.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨3944, .support (SupportBatch7.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨3945, .support (SupportBatch7.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨3946, .support (SupportBatch7.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨3947, .support (SupportBatch7.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨3948, .support (SupportBatch7.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨3949, .support (SupportBatch7.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨3951, .support (SupportBatch7.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨3952, .support (SupportBatch7.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨3953, .support (SupportBatch7.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨3954, .support (SupportBatch7.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨3957, .support (SupportBatch7.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨3959, .support (SupportBatch7.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨3960, .support (SupportBatch7.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨3961, .support (SupportBatch7.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨3962, .support (SupportBatch7.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨3963, .support (SupportBatch7.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨3964, .support (SupportBatch7.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨3965, .support (SupportBatch7.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨3966, .support (SupportBatch8.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨3967, .support (SupportBatch8.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨3968, .support (SupportBatch8.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨3969, .support (SupportBatch8.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨3970, .support (SupportBatch8.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨3971, .support (SupportBatch8.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨3972, .support (SupportBatch8.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨3973, .support (SupportBatch8.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨3974, .support (SupportBatch8.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨3975, .support (SupportBatch8.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨3976, .support (SupportBatch8.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨3979, .support (SupportBatch8.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨3980, .support (SupportBatch8.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨3981, .support (SupportBatch8.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨3982, .support (SupportBatch8.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨3983, .support (SupportBatch8.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨3984, .support (SupportBatch8.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨3985, .support (SupportBatch8.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨3986, .support (SupportBatch8.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨3987, .support (SupportBatch8.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨3990, .support (SupportBatch8.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨3991, .support (SupportBatch8.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨3992, .support (SupportBatch8.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨3993, .support (SupportBatch8.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨3995, .support (SupportBatch8.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨3996, .support (SupportBatch8.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨3997, .support (SupportBatch8.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨3998, .support (SupportBatch8.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block20.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block20.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes20
