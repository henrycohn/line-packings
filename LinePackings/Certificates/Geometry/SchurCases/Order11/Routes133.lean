module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block133
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch40
public import LinePackings.Certificates.Cases.Order11.SupportBatch41

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes133
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨18008, .support (SupportBatch40.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok46 (by rfl) (by rfl))⟩,
  ⟨18010, .support (SupportBatch40.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok46 (by rfl) (by rfl))⟩,
  ⟨18015, .support (SupportBatch40.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok47 (by rfl) (by rfl))⟩,
  ⟨18017, .support (SupportBatch40.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok47 (by rfl) (by rfl))⟩,
  ⟨18018, .support (SupportBatch40.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok47 (by rfl) (by rfl))⟩,
  ⟨18022, .support (SupportBatch40.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok47 (by rfl) (by rfl))⟩,
  ⟨18024, .positive (stress1Chunk_sound StressBatch2.ok5 18024 (by decide))⟩,
  ⟨18025, .support (SupportBatch40.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok48 (by rfl) (by rfl))⟩,
  ⟨18026, .support (SupportBatch40.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok48 (by rfl) (by rfl))⟩,
  ⟨18028, .support (SupportBatch40.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok48 (by rfl) (by rfl))⟩,
  ⟨18036, .support (SupportBatch40.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok49 (by rfl) (by rfl))⟩,
  ⟨18038, .support (SupportBatch40.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok49 (by rfl) (by rfl))⟩,
  ⟨18041, .support (SupportBatch40.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok49 (by rfl) (by rfl))⟩,
  ⟨18046, .positive (stress1Chunk_sound StressBatch2.ok6 18046 (by decide))⟩,
  ⟨18050, .support (SupportBatch41.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok0 (by rfl) (by rfl))⟩,
  ⟨18053, .support (SupportBatch41.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok0 (by rfl) (by rfl))⟩,
  ⟨18059, .support (SupportBatch41.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok0 (by rfl) (by rfl))⟩,
  ⟨18060, .support (SupportBatch41.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok0 (by rfl) (by rfl))⟩,
  ⟨18063, .support (SupportBatch41.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok1 (by rfl) (by rfl))⟩,
  ⟨18064, .support (SupportBatch41.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok1 (by rfl) (by rfl))⟩,
  ⟨18067, .support (SupportBatch41.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok1 (by rfl) (by rfl))⟩,
  ⟨18068, .positive (stress1Chunk_sound StressBatch2.ok6 18068 (by decide))⟩,
  ⟨18070, .support (SupportBatch41.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok1 (by rfl) (by rfl))⟩,
  ⟨18071, .support (SupportBatch41.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok2 (by rfl) (by rfl))⟩,
  ⟨18076, .support (SupportBatch41.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok2 (by rfl) (by rfl))⟩,
  ⟨18079, .support (SupportBatch41.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok2 (by rfl) (by rfl))⟩,
  ⟨18086, .support (SupportBatch41.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok2 (by rfl) (by rfl))⟩,
  ⟨18094, .support (SupportBatch41.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok3 (by rfl) (by rfl))⟩,
  ⟨18099, .support (SupportBatch41.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok3 (by rfl) (by rfl))⟩,
  ⟨18100, .support (SupportBatch41.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok4 (by rfl) (by rfl))⟩,
  ⟨18103, .support (SupportBatch41.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok4 (by rfl) (by rfl))⟩,
  ⟨18104, .support (SupportBatch41.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok4 (by rfl) (by rfl))⟩,
  ⟨18106, .support (SupportBatch41.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok4 (by rfl) (by rfl))⟩,
  ⟨18108, .support (SupportBatch41.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok5 (by rfl) (by rfl))⟩,
  ⟨18109, .positive (stress1Chunk_sound StressBatch2.ok6 18109 (by decide))⟩,
  ⟨18110, .support (SupportBatch41.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok5 (by rfl) (by rfl))⟩,
  ⟨18112, .support (SupportBatch41.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok5 (by rfl) (by rfl))⟩,
  ⟨18113, .support (SupportBatch41.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok6 (by rfl) (by rfl))⟩,
  ⟨18114, .support (SupportBatch41.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok6 (by rfl) (by rfl))⟩,
  ⟨18116, .support (SupportBatch41.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok6 (by rfl) (by rfl))⟩,
  ⟨18118, .positive (stress1Chunk_sound StressBatch2.ok6 18118 (by decide))⟩,
  ⟨18119, .support (SupportBatch41.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok6 (by rfl) (by rfl))⟩,
  ⟨18120, .support (SupportBatch41.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok7 (by rfl) (by rfl))⟩,
  ⟨18121, .support (SupportBatch41.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok7 (by rfl) (by rfl))⟩,
  ⟨18122, .support (SupportBatch41.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok7 (by rfl) (by rfl))⟩,
  ⟨18131, .support (SupportBatch41.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok7 (by rfl) (by rfl))⟩,
  ⟨18141, .support (SupportBatch41.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok8 (by rfl) (by rfl))⟩,
  ⟨18145, .support (SupportBatch41.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok8 (by rfl) (by rfl))⟩,
  ⟨18149, .support (SupportBatch41.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok8 (by rfl) (by rfl))⟩,
  ⟨18156, .support (SupportBatch41.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok8 (by rfl) (by rfl))⟩,
  ⟨18168, .support (SupportBatch41.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok9 (by rfl) (by rfl))⟩,
  ⟨18172, .support (SupportBatch41.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok9 (by rfl) (by rfl))⟩,
  ⟨18178, .support (SupportBatch41.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok9 (by rfl) (by rfl))⟩,
  ⟨18183, .support (SupportBatch41.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok10 (by rfl) (by rfl))⟩,
  ⟨18184, .support (SupportBatch41.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok10 (by rfl) (by rfl))⟩,
  ⟨18189, .support (SupportBatch41.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok10 (by rfl) (by rfl))⟩,
  ⟨18196, .support (SupportBatch41.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok10 (by rfl) (by rfl))⟩,
  ⟨18201, .support (SupportBatch41.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok11 (by rfl) (by rfl))⟩,
  ⟨18203, .support (SupportBatch41.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok11 (by rfl) (by rfl))⟩,
  ⟨18207, .support (SupportBatch41.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok11 (by rfl) (by rfl))⟩,
  ⟨18212, .support (SupportBatch41.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok11 (by rfl) (by rfl))⟩,
  ⟨18214, .support (SupportBatch41.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok12 (by rfl) (by rfl))⟩,
  ⟨18216, .support (SupportBatch41.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok12 (by rfl) (by rfl))⟩,
  ⟨18226, .support (SupportBatch41.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block133.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block133.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes133
