module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block41
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch10
public import LinePackings.Certificates.Cases.Order12.SupportBatch11

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes41
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨3034, .support (SupportBatch10.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨3036, .support (SupportBatch10.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨3038, .support (SupportBatch10.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok43 (by rfl) (by rfl))⟩,
  ⟨3039, .support (SupportBatch10.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨3040, .support (SupportBatch10.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨3042, .support (SupportBatch10.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨3044, .support (SupportBatch10.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok44 (by rfl) (by rfl))⟩,
  ⟨3045, .support (SupportBatch10.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨3046, .positive (stress1Chunk_sound StressBatch1.ok1 3046 (by decide))⟩,
  ⟨3047, .support (SupportBatch10.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨3050, .support (SupportBatch10.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨3051, .support (SupportBatch10.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok45 (by rfl) (by rfl))⟩,
  ⟨3052, .support (SupportBatch10.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨3053, .positive (stress1Chunk_sound StressBatch1.ok1 3053 (by decide))⟩,
  ⟨3055, .positive (stress1Chunk_sound StressBatch1.ok1 3055 (by decide))⟩,
  ⟨3056, .positive (stress1Chunk_sound StressBatch1.ok1 3056 (by decide))⟩,
  ⟨3057, .support (SupportBatch10.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨3058, .support (SupportBatch10.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨3059, .positive (stress1Chunk_sound StressBatch1.ok1 3059 (by decide))⟩,
  ⟨3060, .support (SupportBatch10.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok46 (by rfl) (by rfl))⟩,
  ⟨3062, .support (SupportBatch10.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨3063, .support (SupportBatch10.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨3064, .support (SupportBatch10.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨3065, .support (SupportBatch10.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok47 (by rfl) (by rfl))⟩,
  ⟨3070, .support (SupportBatch10.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok48 (by rfl) (by rfl))⟩,
  ⟨3071, .support (SupportBatch10.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok48 (by rfl) (by rfl))⟩,
  ⟨3073, .positive (stress1Chunk_sound StressBatch1.ok1 3073 (by decide))⟩,
  ⟨3074, .support (SupportBatch10.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok48 (by rfl) (by rfl))⟩,
  ⟨3075, .support (SupportBatch10.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok48 (by rfl) (by rfl))⟩,
  ⟨3076, .positive (stress1Chunk_sound StressBatch1.ok1 3076 (by decide))⟩,
  ⟨3077, .support (SupportBatch10.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok49 (by rfl) (by rfl))⟩,
  ⟨3078, .support (SupportBatch10.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok49 (by rfl) (by rfl))⟩,
  ⟨3079, .support (SupportBatch10.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok49 (by rfl) (by rfl))⟩,
  ⟨3082, .support (SupportBatch10.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok49 (by rfl) (by rfl))⟩,
  ⟨3083, .support (SupportBatch11.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok0 (by rfl) (by rfl))⟩,
  ⟨3084, .positive (stress1Chunk_sound StressBatch1.ok1 3084 (by decide))⟩,
  ⟨3085, .support (SupportBatch11.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok0 (by rfl) (by rfl))⟩,
  ⟨3086, .support (SupportBatch11.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok0 (by rfl) (by rfl))⟩,
  ⟨3087, .positive (stress1Chunk_sound StressBatch1.ok1 3087 (by decide))⟩,
  ⟨3088, .positive (stress1Chunk_sound StressBatch1.ok2 3088 (by decide))⟩,
  ⟨3089, .support (SupportBatch11.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok0 (by rfl) (by rfl))⟩,
  ⟨3090, .support (SupportBatch11.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok1 (by rfl) (by rfl))⟩,
  ⟨3091, .support (SupportBatch11.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok1 (by rfl) (by rfl))⟩,
  ⟨3092, .support (SupportBatch11.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok1 (by rfl) (by rfl))⟩,
  ⟨3101, .support (SupportBatch11.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok1 (by rfl) (by rfl))⟩,
  ⟨3103, .support (SupportBatch11.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok2 (by rfl) (by rfl))⟩,
  ⟨3104, .support (SupportBatch11.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok2 (by rfl) (by rfl))⟩,
  ⟨3105, .support (SupportBatch11.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok2 (by rfl) (by rfl))⟩,
  ⟨3107, .support (SupportBatch11.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok2 (by rfl) (by rfl))⟩,
  ⟨3111, .support (SupportBatch11.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok3 (by rfl) (by rfl))⟩,
  ⟨3113, .support (SupportBatch11.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok3 (by rfl) (by rfl))⟩,
  ⟨3114, .support (SupportBatch11.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok3 (by rfl) (by rfl))⟩,
  ⟨3117, .support (SupportBatch11.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok3 (by rfl) (by rfl))⟩,
  ⟨3121, .support (SupportBatch11.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok4 (by rfl) (by rfl))⟩,
  ⟨3122, .support (SupportBatch11.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok4 (by rfl) (by rfl))⟩,
  ⟨3124, .support (SupportBatch11.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok4 (by rfl) (by rfl))⟩,
  ⟨3125, .support (SupportBatch11.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok4 (by rfl) (by rfl))⟩,
  ⟨3126, .support (SupportBatch11.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok5 (by rfl) (by rfl))⟩,
  ⟨3127, .support (SupportBatch11.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok5 (by rfl) (by rfl))⟩,
  ⟨3134, .support (SupportBatch11.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok5 (by rfl) (by rfl))⟩,
  ⟨3135, .support (SupportBatch11.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok5 (by rfl) (by rfl))⟩,
  ⟨3136, .support (SupportBatch11.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok6 (by rfl) (by rfl))⟩,
  ⟨3138, .support (SupportBatch11.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok6 (by rfl) (by rfl))⟩,
  ⟨3140, .support (SupportBatch11.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok6 (by rfl) (by rfl))⟩,
  ⟨3144, .support (SupportBatch11.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok6 (by rfl) (by rfl))⟩,
  ⟨3145, .support (SupportBatch11.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok7 (by rfl) (by rfl))⟩,
  ⟨3146, .support (SupportBatch11.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok7 (by rfl) (by rfl))⟩,
  ⟨3147, .support (SupportBatch11.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok7 (by rfl) (by rfl))⟩,
  ⟨3148, .support (SupportBatch11.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok7 (by rfl) (by rfl))⟩,
  ⟨3149, .support (SupportBatch11.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok8 (by rfl) (by rfl))⟩,
  ⟨3152, .support (SupportBatch11.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok8 (by rfl) (by rfl))⟩,
  ⟨3155, .support (SupportBatch11.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block41.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block41.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes41
