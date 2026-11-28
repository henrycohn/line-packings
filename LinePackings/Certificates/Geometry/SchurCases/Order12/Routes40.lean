module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block40
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes40
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2955, .support (SupportBatch10.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨2956, .support (SupportBatch10.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨2957, .support (SupportBatch10.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨2958, .support (SupportBatch10.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨2959, .support (SupportBatch10.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨2960, .support (SupportBatch10.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok29 (by rfl) (by rfl))⟩,
  ⟨2961, .support (SupportBatch10.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨2962, .support (SupportBatch10.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨2963, .support (SupportBatch10.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨2965, .support (SupportBatch10.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok30 (by rfl) (by rfl))⟩,
  ⟨2966, .support (SupportBatch10.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨2967, .support (SupportBatch10.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨2969, .support (SupportBatch10.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨2970, .support (SupportBatch10.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok31 (by rfl) (by rfl))⟩,
  ⟨2971, .support (SupportBatch10.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨2972, .support (SupportBatch10.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨2973, .support (SupportBatch10.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨2974, .support (SupportBatch10.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok32 (by rfl) (by rfl))⟩,
  ⟨2975, .support (SupportBatch10.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨2976, .support (SupportBatch10.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨2978, .support (SupportBatch10.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨2979, .support (SupportBatch10.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok33 (by rfl) (by rfl))⟩,
  ⟨2981, .support (SupportBatch10.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨2982, .support (SupportBatch10.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨2983, .support (SupportBatch10.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨2984, .support (SupportBatch10.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok34 (by rfl) (by rfl))⟩,
  ⟨2985, .support (SupportBatch10.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨2986, .support (SupportBatch10.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨2987, .support (SupportBatch10.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨2988, .support (SupportBatch10.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok35 (by rfl) (by rfl))⟩,
  ⟨2989, .support (SupportBatch10.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨2990, .support (SupportBatch10.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨2991, .support (SupportBatch10.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨2992, .support (SupportBatch10.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok36 (by rfl) (by rfl))⟩,
  ⟨2994, .support (SupportBatch10.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨2995, .support (SupportBatch10.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨2996, .support (SupportBatch10.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨2997, .support (SupportBatch10.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok37 (by rfl) (by rfl))⟩,
  ⟨2998, .support (SupportBatch10.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨2999, .support (SupportBatch10.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨3000, .support (SupportBatch10.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨3001, .support (SupportBatch10.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok38 (by rfl) (by rfl))⟩,
  ⟨3002, .support (SupportBatch10.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨3003, .support (SupportBatch10.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨3004, .support (SupportBatch10.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨3005, .support (SupportBatch10.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok39 (by rfl) (by rfl))⟩,
  ⟨3006, .support (SupportBatch10.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨3007, .support (SupportBatch10.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨3008, .support (SupportBatch10.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨3009, .support (SupportBatch10.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok40 (by rfl) (by rfl))⟩,
  ⟨3010, .support (SupportBatch10.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok41 (by rfl) (by rfl))⟩,
  ⟨3011, .support (SupportBatch10.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok41 (by rfl) (by rfl))⟩,
  ⟨3021, .positive (stress1Chunk_sound StressBatch1.ok1 3021 (by decide))⟩,
  ⟨3023, .positive (stress1Chunk_sound StressBatch1.ok1 3023 (by decide))⟩,
  ⟨3024, .support (SupportBatch10.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok41 (by rfl) (by rfl))⟩,
  ⟨3025, .support (SupportBatch10.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok41 (by rfl) (by rfl))⟩,
  ⟨3026, .support (SupportBatch10.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨3029, .support (SupportBatch10.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨3030, .support (SupportBatch10.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨3031, .support (SupportBatch10.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok42 (by rfl) (by rfl))⟩,
  ⟨3033, .support (SupportBatch10.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block40.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block40.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes40
