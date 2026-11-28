module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block70
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch16
public import LinePackings.Certificates.Cases.Order12.SupportBatch17

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes70
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4864, .support (SupportBatch16.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok45 (by rfl) (by rfl))⟩,
  ⟨4865, .support (SupportBatch16.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok45 (by rfl) (by rfl))⟩,
  ⟨4866, .support (SupportBatch16.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok46 (by rfl) (by rfl))⟩,
  ⟨4867, .positive (stress1Chunk_sound StressBatch1.ok4 4867 (by decide))⟩,
  ⟨4868, .support (SupportBatch16.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok46 (by rfl) (by rfl))⟩,
  ⟨4869, .support (SupportBatch16.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok46 (by rfl) (by rfl))⟩,
  ⟨4870, .support (SupportBatch16.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok46 (by rfl) (by rfl))⟩,
  ⟨4871, .support (SupportBatch16.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok47 (by rfl) (by rfl))⟩,
  ⟨4872, .positive (stress1Chunk_sound StressBatch1.ok4 4872 (by decide))⟩,
  ⟨4873, .positive (stress1Chunk_sound StressBatch1.ok4 4873 (by decide))⟩,
  ⟨4874, .support (SupportBatch16.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok47 (by rfl) (by rfl))⟩,
  ⟨4875, .support (SupportBatch16.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok47 (by rfl) (by rfl))⟩,
  ⟨4877, .support (SupportBatch16.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok47 (by rfl) (by rfl))⟩,
  ⟨4878, .support (SupportBatch16.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok48 (by rfl) (by rfl))⟩,
  ⟨4879, .support (SupportBatch16.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok48 (by rfl) (by rfl))⟩,
  ⟨4880, .support (SupportBatch16.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok48 (by rfl) (by rfl))⟩,
  ⟨4881, .support (SupportBatch16.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok48 (by rfl) (by rfl))⟩,
  ⟨4882, .support (SupportBatch16.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok49 (by rfl) (by rfl))⟩,
  ⟨4883, .support (SupportBatch16.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok49 (by rfl) (by rfl))⟩,
  ⟨4884, .support (SupportBatch16.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok49 (by rfl) (by rfl))⟩,
  ⟨4885, .support (SupportBatch16.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok49 (by rfl) (by rfl))⟩,
  ⟨4886, .support (SupportBatch17.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok0 (by rfl) (by rfl))⟩,
  ⟨4887, .support (SupportBatch17.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok0 (by rfl) (by rfl))⟩,
  ⟨4888, .support (SupportBatch17.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok0 (by rfl) (by rfl))⟩,
  ⟨4889, .support (SupportBatch17.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok0 (by rfl) (by rfl))⟩,
  ⟨4890, .positive (stress1Chunk_sound StressBatch1.ok4 4890 (by decide))⟩,
  ⟨4891, .positive (stress1Chunk_sound StressBatch1.ok4 4891 (by decide))⟩,
  ⟨4892, .positive (stress1Chunk_sound StressBatch1.ok4 4892 (by decide))⟩,
  ⟨4893, .support (SupportBatch17.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok1 (by rfl) (by rfl))⟩,
  ⟨4894, .positive (stress1Chunk_sound StressBatch1.ok4 4894 (by decide))⟩,
  ⟨4895, .support (SupportBatch17.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok1 (by rfl) (by rfl))⟩,
  ⟨4896, .support (SupportBatch17.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok1 (by rfl) (by rfl))⟩,
  ⟨4897, .support (SupportBatch17.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok1 (by rfl) (by rfl))⟩,
  ⟨4898, .support (SupportBatch17.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok2 (by rfl) (by rfl))⟩,
  ⟨4899, .support (SupportBatch17.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok2 (by rfl) (by rfl))⟩,
  ⟨4900, .support (SupportBatch17.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok2 (by rfl) (by rfl))⟩,
  ⟨4901, .support (SupportBatch17.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok2 (by rfl) (by rfl))⟩,
  ⟨4902, .support (SupportBatch17.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok3 (by rfl) (by rfl))⟩,
  ⟨4903, .support (SupportBatch17.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok3 (by rfl) (by rfl))⟩,
  ⟨4904, .support (SupportBatch17.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok3 (by rfl) (by rfl))⟩,
  ⟨4905, .support (SupportBatch17.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok3 (by rfl) (by rfl))⟩,
  ⟨4906, .support (SupportBatch17.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok4 (by rfl) (by rfl))⟩,
  ⟨4907, .support (SupportBatch17.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok4 (by rfl) (by rfl))⟩,
  ⟨4908, .support (SupportBatch17.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok4 (by rfl) (by rfl))⟩,
  ⟨4909, .support (SupportBatch17.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok4 (by rfl) (by rfl))⟩,
  ⟨4914, .support (SupportBatch17.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok5 (by rfl) (by rfl))⟩,
  ⟨4915, .positive (stress1Chunk_sound StressBatch1.ok4 4915 (by decide))⟩,
  ⟨4916, .support (SupportBatch17.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok5 (by rfl) (by rfl))⟩,
  ⟨4917, .support (SupportBatch17.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok5 (by rfl) (by rfl))⟩,
  ⟨4918, .support (SupportBatch17.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok5 (by rfl) (by rfl))⟩,
  ⟨4919, .support (SupportBatch17.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok6 (by rfl) (by rfl))⟩,
  ⟨4920, .support (SupportBatch17.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok6 (by rfl) (by rfl))⟩,
  ⟨4921, .support (SupportBatch17.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok6 (by rfl) (by rfl))⟩,
  ⟨4922, .support (SupportBatch17.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok6 (by rfl) (by rfl))⟩,
  ⟨4923, .support (SupportBatch17.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok7 (by rfl) (by rfl))⟩,
  ⟨4924, .support (SupportBatch17.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok7 (by rfl) (by rfl))⟩,
  ⟨4925, .support (SupportBatch17.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok7 (by rfl) (by rfl))⟩,
  ⟨4927, .support (SupportBatch17.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok7 (by rfl) (by rfl))⟩,
  ⟨4928, .support (SupportBatch17.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok8 (by rfl) (by rfl))⟩,
  ⟨4929, .support (SupportBatch17.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok8 (by rfl) (by rfl))⟩,
  ⟨4930, .support (SupportBatch17.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok8 (by rfl) (by rfl))⟩,
  ⟨4931, .support (SupportBatch17.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok8 (by rfl) (by rfl))⟩,
  ⟨4932, .support (SupportBatch17.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block70.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block70.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes70
