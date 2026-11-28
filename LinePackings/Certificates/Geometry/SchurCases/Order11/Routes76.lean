module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block76
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch24
public import LinePackings.Certificates.Cases.Order11.SupportBatch25

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes76
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11820, .support (SupportBatch24.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok43 (by rfl) (by rfl))⟩,
  ⟨11821, .support (SupportBatch24.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok43 (by rfl) (by rfl))⟩,
  ⟨11823, .support (SupportBatch24.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok43 (by rfl) (by rfl))⟩,
  ⟨11928, .support (SupportBatch24.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok44 (by rfl) (by rfl))⟩,
  ⟨11934, .support (SupportBatch24.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok44 (by rfl) (by rfl))⟩,
  ⟨11936, .positive (stress1Chunk_sound StressBatch1.ok12 11936 (by decide))⟩,
  ⟨11937, .support (SupportBatch24.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok44 (by rfl) (by rfl))⟩,
  ⟨11938, .support (SupportBatch24.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok44 (by rfl) (by rfl))⟩,
  ⟨11939, .positive (stress1Chunk_sound StressBatch1.ok12 11939 (by decide))⟩,
  ⟨11940, .support (SupportBatch24.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok45 (by rfl) (by rfl))⟩,
  ⟨11943, .support (SupportBatch24.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok45 (by rfl) (by rfl))⟩,
  ⟨11944, .support (SupportBatch24.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok45 (by rfl) (by rfl))⟩,
  ⟨11948, .support (SupportBatch24.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok45 (by rfl) (by rfl))⟩,
  ⟨11952, .support (SupportBatch24.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok46 (by rfl) (by rfl))⟩,
  ⟨11957, .support (SupportBatch24.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok46 (by rfl) (by rfl))⟩,
  ⟨11958, .support (SupportBatch24.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok46 (by rfl) (by rfl))⟩,
  ⟨11960, .support (SupportBatch24.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok46 (by rfl) (by rfl))⟩,
  ⟨11964, .support (SupportBatch24.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok47 (by rfl) (by rfl))⟩,
  ⟨11978, .support (SupportBatch24.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok47 (by rfl) (by rfl))⟩,
  ⟨11983, .positive (stress1Chunk_sound StressBatch1.ok12 11983 (by decide))⟩,
  ⟨11991, .positive (stress1Chunk_sound StressBatch1.ok12 11991 (by decide))⟩,
  ⟨11992, .support (SupportBatch24.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok47 (by rfl) (by rfl))⟩,
  ⟨11994, .support (SupportBatch24.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok48 (by rfl) (by rfl))⟩,
  ⟨11995, .support (SupportBatch24.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok48 (by rfl) (by rfl))⟩,
  ⟨12005, .support (SupportBatch24.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok48 (by rfl) (by rfl))⟩,
  ⟨12012, .support (SupportBatch24.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok48 (by rfl) (by rfl))⟩,
  ⟨12015, .support (SupportBatch24.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok49 (by rfl) (by rfl))⟩,
  ⟨12016, .support (SupportBatch24.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok49 (by rfl) (by rfl))⟩,
  ⟨12021, .support (SupportBatch25.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok0 (by rfl) (by rfl))⟩,
  ⟨12022, .support (SupportBatch25.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok0 (by rfl) (by rfl))⟩,
  ⟨12025, .support (SupportBatch25.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok1 (by rfl) (by rfl))⟩,
  ⟨12028, .positive (stress1Chunk_sound StressBatch1.ok12 12028 (by decide))⟩,
  ⟨12029, .support (SupportBatch25.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok1 (by rfl) (by rfl))⟩,
  ⟨12030, .support (SupportBatch25.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok1 (by rfl) (by rfl))⟩,
  ⟨12034, .support (SupportBatch25.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok2 (by rfl) (by rfl))⟩,
  ⟨12035, .support (SupportBatch25.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok2 (by rfl) (by rfl))⟩,
  ⟨12038, .support (SupportBatch25.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok2 (by rfl) (by rfl))⟩,
  ⟨12041, .positive (stress1Chunk_sound StressBatch1.ok12 12041 (by decide))⟩,
  ⟨12042, .support (SupportBatch25.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok3 (by rfl) (by rfl))⟩,
  ⟨12043, .support (SupportBatch25.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok3 (by rfl) (by rfl))⟩,
  ⟨12044, .support (SupportBatch25.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok3 (by rfl) (by rfl))⟩,
  ⟨12046, .support (SupportBatch25.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok3 (by rfl) (by rfl))⟩,
  ⟨12047, .support (SupportBatch25.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok4 (by rfl) (by rfl))⟩,
  ⟨12048, .support (SupportBatch25.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok4 (by rfl) (by rfl))⟩,
  ⟨12051, .support (SupportBatch25.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok4 (by rfl) (by rfl))⟩,
  ⟨12052, .support (SupportBatch25.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok4 (by rfl) (by rfl))⟩,
  ⟨12053, .support (SupportBatch25.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok5 (by rfl) (by rfl))⟩,
  ⟨12054, .positive (stress1Chunk_sound StressBatch1.ok12 12054 (by decide))⟩,
  ⟨12057, .positive (stress1Chunk_sound StressBatch1.ok12 12057 (by decide))⟩,
  ⟨12059, .support (SupportBatch25.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok5 (by rfl) (by rfl))⟩,
  ⟨12060, .support (SupportBatch25.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok5 (by rfl) (by rfl))⟩,
  ⟨12061, .support (SupportBatch25.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok5 (by rfl) (by rfl))⟩,
  ⟨12064, .support (SupportBatch25.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok6 (by rfl) (by rfl))⟩,
  ⟨12068, .support (SupportBatch25.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok6 (by rfl) (by rfl))⟩,
  ⟨12075, .positive (stress1Chunk_sound StressBatch1.ok12 12075 (by decide))⟩,
  ⟨12076, .support (SupportBatch25.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok6 (by rfl) (by rfl))⟩,
  ⟨12077, .support (SupportBatch25.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok6 (by rfl) (by rfl))⟩,
  ⟨12078, .support (SupportBatch25.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok7 (by rfl) (by rfl))⟩,
  ⟨12084, .support (SupportBatch25.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok7 (by rfl) (by rfl))⟩,
  ⟨12085, .support (SupportBatch25.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok7 (by rfl) (by rfl))⟩,
  ⟨12086, .support (SupportBatch25.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok7 (by rfl) (by rfl))⟩,
  ⟨12087, .support (SupportBatch25.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok8 (by rfl) (by rfl))⟩,
  ⟨12089, .support (SupportBatch25.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok8 (by rfl) (by rfl))⟩,
  ⟨12090, .positive (stress1Chunk_sound StressBatch1.ok12 12090 (by decide))⟩,
  ⟨12091, .support (SupportBatch25.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok8 (by rfl) (by rfl))⟩,
  ⟨12092, .support (SupportBatch25.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok8 (by rfl) (by rfl))⟩,
  ⟨12093, .support (SupportBatch25.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok9 (by rfl) (by rfl))⟩,
  ⟨12094, .support (SupportBatch25.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok9 (by rfl) (by rfl))⟩,
  ⟨12095, .support (SupportBatch25.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok9 (by rfl) (by rfl))⟩,
  ⟨12096, .support (SupportBatch25.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok9 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block76.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block76.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes76
