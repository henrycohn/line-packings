module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block54
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch18

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes54
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨9833, .support (SupportBatch18.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok28 (by rfl) (by rfl))⟩,
  ⟨9834, .support (SupportBatch18.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok28 (by rfl) (by rfl))⟩,
  ⟨9836, .support (SupportBatch18.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok28 (by rfl) (by rfl))⟩,
  ⟨9837, .support (SupportBatch18.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok29 (by rfl) (by rfl))⟩,
  ⟨9849, .support (SupportBatch18.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok29 (by rfl) (by rfl))⟩,
  ⟨9850, .support (SupportBatch18.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok29 (by rfl) (by rfl))⟩,
  ⟨9851, .support (SupportBatch18.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok29 (by rfl) (by rfl))⟩,
  ⟨9852, .support (SupportBatch18.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok30 (by rfl) (by rfl))⟩,
  ⟨9853, .support (SupportBatch18.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok30 (by rfl) (by rfl))⟩,
  ⟨9854, .support (SupportBatch18.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok30 (by rfl) (by rfl))⟩,
  ⟨9856, .support (SupportBatch18.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok30 (by rfl) (by rfl))⟩,
  ⟨9857, .support (SupportBatch18.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok31 (by rfl) (by rfl))⟩,
  ⟨9858, .support (SupportBatch18.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok31 (by rfl) (by rfl))⟩,
  ⟨9859, .support (SupportBatch18.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok31 (by rfl) (by rfl))⟩,
  ⟨9860, .support (SupportBatch18.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok31 (by rfl) (by rfl))⟩,
  ⟨9873, .positive (stress1Chunk_sound StressBatch1.ok8 9873 (by decide))⟩,
  ⟨9874, .positive (stress1Chunk_sound StressBatch1.ok9 9874 (by decide))⟩,
  ⟨9916, .positive (stress1Chunk_sound StressBatch1.ok9 9916 (by decide))⟩,
  ⟨9930, .positive (stress1Chunk_sound StressBatch1.ok9 9930 (by decide))⟩,
  ⟨9970, .positive (stress1Chunk_sound StressBatch1.ok9 9970 (by decide))⟩,
  ⟨9974, .positive (stress1Chunk_sound StressBatch1.ok9 9974 (by decide))⟩,
  ⟨9983, .support (SupportBatch18.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok32 (by rfl) (by rfl))⟩,
  ⟨9984, .support (SupportBatch18.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok32 (by rfl) (by rfl))⟩,
  ⟨9985, .support (SupportBatch18.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok32 (by rfl) (by rfl))⟩,
  ⟨9986, .support (SupportBatch18.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok33 (by rfl) (by rfl))⟩,
  ⟨9991, .support (SupportBatch18.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok33 (by rfl) (by rfl))⟩,
  ⟨9992, .support (SupportBatch18.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok33 (by rfl) (by rfl))⟩,
  ⟨9994, .support (SupportBatch18.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok33 (by rfl) (by rfl))⟩,
  ⟨9998, .positive (stress1Chunk_sound StressBatch1.ok9 9998 (by decide))⟩,
  ⟨9999, .support (SupportBatch18.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok34 (by rfl) (by rfl))⟩,
  ⟨10001, .support (SupportBatch18.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok34 (by rfl) (by rfl))⟩,
  ⟨10002, .support (SupportBatch18.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok34 (by rfl) (by rfl))⟩,
  ⟨10003, .support (SupportBatch18.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok34 (by rfl) (by rfl))⟩,
  ⟨10004, .support (SupportBatch18.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok35 (by rfl) (by rfl))⟩,
  ⟨10005, .support (SupportBatch18.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok35 (by rfl) (by rfl))⟩,
  ⟨10006, .support (SupportBatch18.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok35 (by rfl) (by rfl))⟩,
  ⟨10008, .positive (stress1Chunk_sound StressBatch1.ok9 10008 (by decide))⟩,
  ⟨10009, .support (SupportBatch18.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok35 (by rfl) (by rfl))⟩,
  ⟨10010, .support (SupportBatch18.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok36 (by rfl) (by rfl))⟩,
  ⟨10011, .support (SupportBatch18.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok36 (by rfl) (by rfl))⟩,
  ⟨10012, .support (SupportBatch18.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok36 (by rfl) (by rfl))⟩,
  ⟨10013, .support (SupportBatch18.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok36 (by rfl) (by rfl))⟩,
  ⟨10014, .positive (stress1Chunk_sound StressBatch1.ok9 10014 (by decide))⟩,
  ⟨10015, .support (SupportBatch18.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok37 (by rfl) (by rfl))⟩,
  ⟨10016, .support (SupportBatch18.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok37 (by rfl) (by rfl))⟩,
  ⟨10017, .support (SupportBatch18.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok37 (by rfl) (by rfl))⟩,
  ⟨10018, .support (SupportBatch18.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok37 (by rfl) (by rfl))⟩,
  ⟨10019, .support (SupportBatch18.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok38 (by rfl) (by rfl))⟩,
  ⟨10021, .support (SupportBatch18.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok38 (by rfl) (by rfl))⟩,
  ⟨10022, .support (SupportBatch18.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok38 (by rfl) (by rfl))⟩,
  ⟨10023, .support (SupportBatch18.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok38 (by rfl) (by rfl))⟩,
  ⟨10024, .support (SupportBatch18.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok39 (by rfl) (by rfl))⟩,
  ⟨10025, .support (SupportBatch18.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok39 (by rfl) (by rfl))⟩,
  ⟨10026, .support (SupportBatch18.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok39 (by rfl) (by rfl))⟩,
  ⟨10027, .support (SupportBatch18.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok39 (by rfl) (by rfl))⟩,
  ⟨10028, .support (SupportBatch18.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok40 (by rfl) (by rfl))⟩,
  ⟨10029, .support (SupportBatch18.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok40 (by rfl) (by rfl))⟩,
  ⟨10030, .support (SupportBatch18.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok40 (by rfl) (by rfl))⟩,
  ⟨10031, .support (SupportBatch18.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok40 (by rfl) (by rfl))⟩,
  ⟨10032, .support (SupportBatch18.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok41 (by rfl) (by rfl))⟩,
  ⟨10033, .support (SupportBatch18.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok41 (by rfl) (by rfl))⟩,
  ⟨10034, .support (SupportBatch18.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok41 (by rfl) (by rfl))⟩,
  ⟨10035, .support (SupportBatch18.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok41 (by rfl) (by rfl))⟩,
  ⟨10036, .support (SupportBatch18.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok42 (by rfl) (by rfl))⟩,
  ⟨10042, .support (SupportBatch18.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok42 (by rfl) (by rfl))⟩,
  ⟨10043, .support (SupportBatch18.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok42 (by rfl) (by rfl))⟩,
  ⟨10044, .support (SupportBatch18.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok42 (by rfl) (by rfl))⟩,
  ⟨10046, .support (SupportBatch18.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok43 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block54.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block54.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes54
