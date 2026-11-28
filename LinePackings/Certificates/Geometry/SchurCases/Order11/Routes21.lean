module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block21
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes21
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨3999, .support (SupportBatch8.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨4000, .support (SupportBatch8.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨4001, .support (SupportBatch8.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨4002, .support (SupportBatch8.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨4003, .support (SupportBatch8.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨4004, .support (SupportBatch8.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨4005, .support (SupportBatch8.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨4006, .support (SupportBatch8.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨4007, .support (SupportBatch8.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨4008, .support (SupportBatch8.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨4009, .support (SupportBatch8.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨4010, .support (SupportBatch8.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨4011, .support (SupportBatch8.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨4012, .support (SupportBatch8.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨4013, .support (SupportBatch8.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨4014, .support (SupportBatch8.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨4015, .support (SupportBatch8.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨4016, .support (SupportBatch8.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨4017, .support (SupportBatch8.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨4018, .support (SupportBatch8.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨4019, .support (SupportBatch8.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨4020, .support (SupportBatch8.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨4021, .support (SupportBatch8.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨4022, .support (SupportBatch8.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨4023, .support (SupportBatch8.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨4024, .support (SupportBatch8.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨4025, .support (SupportBatch8.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨4026, .support (SupportBatch8.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨4027, .support (SupportBatch8.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨4028, .support (SupportBatch8.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨4029, .support (SupportBatch8.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨4030, .support (SupportBatch8.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨4031, .support (SupportBatch8.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨4032, .support (SupportBatch8.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨4033, .support (SupportBatch8.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨4034, .support (SupportBatch8.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨4035, .support (SupportBatch8.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨4036, .support (SupportBatch8.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨4037, .support (SupportBatch8.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨4038, .support (SupportBatch8.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨4040, .support (SupportBatch8.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨4046, .support (SupportBatch8.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨4054, .support (SupportBatch8.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨4056, .support (SupportBatch8.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨4057, .support (SupportBatch8.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨4058, .support (SupportBatch8.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨4060, .support (SupportBatch8.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨4064, .support (SupportBatch8.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨4066, .support (SupportBatch8.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨4067, .positive (stress1Chunk_sound StressBatch1.ok1 4067 (by decide))⟩,
  ⟨4068, .support (SupportBatch8.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨4070, .support (SupportBatch8.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨4071, .positive (stress1Chunk_sound StressBatch1.ok1 4071 (by decide))⟩,
  ⟨4072, .support (SupportBatch8.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨4073, .support (SupportBatch8.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨4075, .support (SupportBatch8.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨4079, .support (SupportBatch8.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨4093, .positive (stress1Chunk_sound StressBatch1.ok1 4093 (by decide))⟩,
  ⟨4094, .support (SupportBatch8.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨4095, .support (SupportBatch8.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨4098, .support (SupportBatch8.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨4099, .support (SupportBatch8.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block21.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block21.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes21
