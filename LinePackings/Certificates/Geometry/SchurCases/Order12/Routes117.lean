module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block117
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch28

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes117
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7916, .support (SupportBatch28.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok3 (by rfl) (by rfl))⟩,
  ⟨7917, .positive (stress1Chunk_sound StressBatch2.ok0 7917 (by decide))⟩,
  ⟨7918, .support (SupportBatch28.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok3 (by rfl) (by rfl))⟩,
  ⟨7919, .support (SupportBatch28.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok4 (by rfl) (by rfl))⟩,
  ⟨7920, .support (SupportBatch28.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok4 (by rfl) (by rfl))⟩,
  ⟨7921, .support (SupportBatch28.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok4 (by rfl) (by rfl))⟩,
  ⟨7922, .support (SupportBatch28.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok4 (by rfl) (by rfl))⟩,
  ⟨7923, .positive (stress1Chunk_sound StressBatch2.ok0 7923 (by decide))⟩,
  ⟨7924, .support (SupportBatch28.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok5 (by rfl) (by rfl))⟩,
  ⟨7925, .support (SupportBatch28.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok5 (by rfl) (by rfl))⟩,
  ⟨7926, .positive (stress1Chunk_sound StressBatch2.ok0 7926 (by decide))⟩,
  ⟨7927, .support (SupportBatch28.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok5 (by rfl) (by rfl))⟩,
  ⟨7928, .support (SupportBatch28.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok5 (by rfl) (by rfl))⟩,
  ⟨7929, .support (SupportBatch28.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok6 (by rfl) (by rfl))⟩,
  ⟨7930, .support (SupportBatch28.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok6 (by rfl) (by rfl))⟩,
  ⟨7931, .positive (stress1Chunk_sound StressBatch2.ok0 7931 (by decide))⟩,
  ⟨7932, .support (SupportBatch28.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok6 (by rfl) (by rfl))⟩,
  ⟨7933, .support (SupportBatch28.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok6 (by rfl) (by rfl))⟩,
  ⟨7934, .support (SupportBatch28.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok7 (by rfl) (by rfl))⟩,
  ⟨7935, .support (SupportBatch28.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok7 (by rfl) (by rfl))⟩,
  ⟨7936, .support (SupportBatch28.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok7 (by rfl) (by rfl))⟩,
  ⟨7937, .positive (stress1Chunk_sound StressBatch2.ok0 7937 (by decide))⟩,
  ⟨7938, .positive (stress1Chunk_sound StressBatch2.ok0 7938 (by decide))⟩,
  ⟨7939, .support (SupportBatch28.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok7 (by rfl) (by rfl))⟩,
  ⟨7942, .support (SupportBatch28.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok8 (by rfl) (by rfl))⟩,
  ⟨7943, .support (SupportBatch28.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok8 (by rfl) (by rfl))⟩,
  ⟨7944, .support (SupportBatch28.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok8 (by rfl) (by rfl))⟩,
  ⟨7945, .positive (stress1Chunk_sound StressBatch2.ok0 7945 (by decide))⟩,
  ⟨7946, .support (SupportBatch28.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok8 (by rfl) (by rfl))⟩,
  ⟨7947, .support (SupportBatch28.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok9 (by rfl) (by rfl))⟩,
  ⟨7948, .support (SupportBatch28.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok9 (by rfl) (by rfl))⟩,
  ⟨7949, .support (SupportBatch28.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok9 (by rfl) (by rfl))⟩,
  ⟨7950, .support (SupportBatch28.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok9 (by rfl) (by rfl))⟩,
  ⟨7951, .support (SupportBatch28.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok10 (by rfl) (by rfl))⟩,
  ⟨7952, .support (SupportBatch28.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok10 (by rfl) (by rfl))⟩,
  ⟨7953, .support (SupportBatch28.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok10 (by rfl) (by rfl))⟩,
  ⟨7954, .support (SupportBatch28.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok10 (by rfl) (by rfl))⟩,
  ⟨7955, .support (SupportBatch28.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok11 (by rfl) (by rfl))⟩,
  ⟨7956, .support (SupportBatch28.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok11 (by rfl) (by rfl))⟩,
  ⟨7957, .support (SupportBatch28.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok11 (by rfl) (by rfl))⟩,
  ⟨7958, .support (SupportBatch28.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok11 (by rfl) (by rfl))⟩,
  ⟨7959, .support (SupportBatch28.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok12 (by rfl) (by rfl))⟩,
  ⟨7960, .support (SupportBatch28.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok12 (by rfl) (by rfl))⟩,
  ⟨7961, .support (SupportBatch28.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok12 (by rfl) (by rfl))⟩,
  ⟨7964, .positive (stress1Chunk_sound StressBatch2.ok0 7964 (by decide))⟩,
  ⟨7965, .positive (stress1Chunk_sound StressBatch2.ok0 7965 (by decide))⟩,
  ⟨7966, .support (SupportBatch28.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok12 (by rfl) (by rfl))⟩,
  ⟨7967, .support (SupportBatch28.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok13 (by rfl) (by rfl))⟩,
  ⟨7968, .support (SupportBatch28.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok13 (by rfl) (by rfl))⟩,
  ⟨7969, .support (SupportBatch28.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok13 (by rfl) (by rfl))⟩,
  ⟨7970, .support (SupportBatch28.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok13 (by rfl) (by rfl))⟩,
  ⟨7971, .positive (stress1Chunk_sound StressBatch2.ok0 7971 (by decide))⟩,
  ⟨7972, .support (SupportBatch28.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok14 (by rfl) (by rfl))⟩,
  ⟨7973, .positive (stress1Chunk_sound StressBatch2.ok0 7973 (by decide))⟩,
  ⟨7974, .support (SupportBatch28.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok14 (by rfl) (by rfl))⟩,
  ⟨7975, .support (SupportBatch28.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok14 (by rfl) (by rfl))⟩,
  ⟨7976, .support (SupportBatch28.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok14 (by rfl) (by rfl))⟩,
  ⟨7977, .support (SupportBatch28.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok15 (by rfl) (by rfl))⟩,
  ⟨7978, .support (SupportBatch28.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok15 (by rfl) (by rfl))⟩,
  ⟨7979, .positive (stress1Chunk_sound StressBatch2.ok0 7979 (by decide))⟩,
  ⟨7980, .positive (stress1Chunk_sound StressBatch2.ok0 7980 (by decide))⟩,
  ⟨7981, .support (SupportBatch28.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok15 (by rfl) (by rfl))⟩,
  ⟨7982, .support (SupportBatch28.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok15 (by rfl) (by rfl))⟩,
  ⟨7983, .support (SupportBatch28.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok16 (by rfl) (by rfl))⟩,
  ⟨7984, .support (SupportBatch28.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok16 (by rfl) (by rfl))⟩,
  ⟨7985, .positive (stress1Chunk_sound StressBatch2.ok0 7985 (by decide))⟩,
  ⟨7986, .support (SupportBatch28.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block117.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block117.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes117
