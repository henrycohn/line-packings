module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block71
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch17

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes71
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨4933, .support (SupportBatch17.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok9 (by rfl) (by rfl))⟩,
  ⟨4934, .support (SupportBatch17.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok9 (by rfl) (by rfl))⟩,
  ⟨4935, .support (SupportBatch17.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok9 (by rfl) (by rfl))⟩,
  ⟨4936, .support (SupportBatch17.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok10 (by rfl) (by rfl))⟩,
  ⟨4937, .support (SupportBatch17.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok10 (by rfl) (by rfl))⟩,
  ⟨4938, .support (SupportBatch17.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok10 (by rfl) (by rfl))⟩,
  ⟨4939, .support (SupportBatch17.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok10 (by rfl) (by rfl))⟩,
  ⟨4940, .support (SupportBatch17.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok11 (by rfl) (by rfl))⟩,
  ⟨4941, .support (SupportBatch17.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok11 (by rfl) (by rfl))⟩,
  ⟨4942, .support (SupportBatch17.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok11 (by rfl) (by rfl))⟩,
  ⟨4943, .support (SupportBatch17.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok11 (by rfl) (by rfl))⟩,
  ⟨4944, .support (SupportBatch17.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok12 (by rfl) (by rfl))⟩,
  ⟨4945, .support (SupportBatch17.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok12 (by rfl) (by rfl))⟩,
  ⟨4946, .positive (stress1Chunk_sound StressBatch1.ok4 4946 (by decide))⟩,
  ⟨4947, .positive (stress1Chunk_sound StressBatch1.ok4 4947 (by decide))⟩,
  ⟨4948, .positive (stress1Chunk_sound StressBatch1.ok4 4948 (by decide))⟩,
  ⟨4949, .positive (stress1Chunk_sound StressBatch1.ok4 4949 (by decide))⟩,
  ⟨4950, .positive (stress1Chunk_sound StressBatch1.ok4 4950 (by decide))⟩,
  ⟨4951, .support (SupportBatch17.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok12 (by rfl) (by rfl))⟩,
  ⟨4952, .support (SupportBatch17.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok12 (by rfl) (by rfl))⟩,
  ⟨4957, .support (SupportBatch17.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok13 (by rfl) (by rfl))⟩,
  ⟨4958, .support (SupportBatch17.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok13 (by rfl) (by rfl))⟩,
  ⟨4959, .support (SupportBatch17.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok13 (by rfl) (by rfl))⟩,
  ⟨4960, .support (SupportBatch17.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok13 (by rfl) (by rfl))⟩,
  ⟨4961, .support (SupportBatch17.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok14 (by rfl) (by rfl))⟩,
  ⟨4962, .support (SupportBatch17.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok14 (by rfl) (by rfl))⟩,
  ⟨4963, .support (SupportBatch17.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok14 (by rfl) (by rfl))⟩,
  ⟨4964, .support (SupportBatch17.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok14 (by rfl) (by rfl))⟩,
  ⟨4965, .support (SupportBatch17.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok15 (by rfl) (by rfl))⟩,
  ⟨4966, .support (SupportBatch17.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok15 (by rfl) (by rfl))⟩,
  ⟨4967, .support (SupportBatch17.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok15 (by rfl) (by rfl))⟩,
  ⟨4968, .support (SupportBatch17.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok15 (by rfl) (by rfl))⟩,
  ⟨4969, .support (SupportBatch17.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok16 (by rfl) (by rfl))⟩,
  ⟨4970, .support (SupportBatch17.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok16 (by rfl) (by rfl))⟩,
  ⟨4971, .support (SupportBatch17.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok16 (by rfl) (by rfl))⟩,
  ⟨4972, .support (SupportBatch17.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok16 (by rfl) (by rfl))⟩,
  ⟨4973, .support (SupportBatch17.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok17 (by rfl) (by rfl))⟩,
  ⟨4974, .positive (stress1Chunk_sound StressBatch1.ok4 4974 (by decide))⟩,
  ⟨4975, .positive (stress1Chunk_sound StressBatch1.ok4 4975 (by decide))⟩,
  ⟨4976, .support (SupportBatch17.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok17 (by rfl) (by rfl))⟩,
  ⟨4977, .support (SupportBatch17.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok17 (by rfl) (by rfl))⟩,
  ⟨4978, .support (SupportBatch17.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok17 (by rfl) (by rfl))⟩,
  ⟨4979, .positive (stress1Chunk_sound StressBatch1.ok4 4979 (by decide))⟩,
  ⟨4980, .support (SupportBatch17.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok18 (by rfl) (by rfl))⟩,
  ⟨4981, .positive (stress1Chunk_sound StressBatch1.ok4 4981 (by decide))⟩,
  ⟨4982, .positive (stress1Chunk_sound StressBatch1.ok4 4982 (by decide))⟩,
  ⟨4983, .support (SupportBatch17.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok18 (by rfl) (by rfl))⟩,
  ⟨4984, .support (SupportBatch17.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok18 (by rfl) (by rfl))⟩,
  ⟨4985, .support (SupportBatch17.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok18 (by rfl) (by rfl))⟩,
  ⟨4986, .support (SupportBatch17.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok19 (by rfl) (by rfl))⟩,
  ⟨4987, .support (SupportBatch17.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok19 (by rfl) (by rfl))⟩,
  ⟨4988, .support (SupportBatch17.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok19 (by rfl) (by rfl))⟩,
  ⟨4989, .support (SupportBatch17.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok19 (by rfl) (by rfl))⟩,
  ⟨4990, .support (SupportBatch17.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok20 (by rfl) (by rfl))⟩,
  ⟨4991, .support (SupportBatch17.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok20 (by rfl) (by rfl))⟩,
  ⟨4992, .support (SupportBatch17.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok20 (by rfl) (by rfl))⟩,
  ⟨4993, .support (SupportBatch17.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok20 (by rfl) (by rfl))⟩,
  ⟨4994, .support (SupportBatch17.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok21 (by rfl) (by rfl))⟩,
  ⟨4995, .support (SupportBatch17.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok21 (by rfl) (by rfl))⟩,
  ⟨4996, .support (SupportBatch17.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok21 (by rfl) (by rfl))⟩,
  ⟨4997, .support (SupportBatch17.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok21 (by rfl) (by rfl))⟩,
  ⟨4998, .support (SupportBatch17.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok22 (by rfl) (by rfl))⟩,
  ⟨5000, .support (SupportBatch17.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok22 (by rfl) (by rfl))⟩,
  ⟨5001, .positive (stress1Chunk_sound StressBatch1.ok4 5001 (by decide))⟩,
  ⟨5002, .support (SupportBatch17.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok22 (by rfl) (by rfl))⟩,
  ⟨5003, .support (SupportBatch17.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block71.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block71.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes71
