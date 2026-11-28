module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block68
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes68
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11156, .support (SupportBatch22.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok35 (by rfl) (by rfl))⟩,
  ⟨11157, .support (SupportBatch22.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok35 (by rfl) (by rfl))⟩,
  ⟨11158, .support (SupportBatch22.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok36 (by rfl) (by rfl))⟩,
  ⟨11159, .support (SupportBatch22.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok36 (by rfl) (by rfl))⟩,
  ⟨11163, .support (SupportBatch22.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok36 (by rfl) (by rfl))⟩,
  ⟨11164, .support (SupportBatch22.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok36 (by rfl) (by rfl))⟩,
  ⟨11165, .support (SupportBatch22.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok37 (by rfl) (by rfl))⟩,
  ⟨11166, .support (SupportBatch22.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok37 (by rfl) (by rfl))⟩,
  ⟨11167, .support (SupportBatch22.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok37 (by rfl) (by rfl))⟩,
  ⟨11168, .support (SupportBatch22.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok37 (by rfl) (by rfl))⟩,
  ⟨11169, .support (SupportBatch22.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok38 (by rfl) (by rfl))⟩,
  ⟨11170, .support (SupportBatch22.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok38 (by rfl) (by rfl))⟩,
  ⟨11171, .support (SupportBatch22.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok38 (by rfl) (by rfl))⟩,
  ⟨11172, .support (SupportBatch22.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok38 (by rfl) (by rfl))⟩,
  ⟨11173, .support (SupportBatch22.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok39 (by rfl) (by rfl))⟩,
  ⟨11174, .support (SupportBatch22.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok39 (by rfl) (by rfl))⟩,
  ⟨11175, .support (SupportBatch22.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok39 (by rfl) (by rfl))⟩,
  ⟨11176, .support (SupportBatch22.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok39 (by rfl) (by rfl))⟩,
  ⟨11177, .support (SupportBatch22.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok40 (by rfl) (by rfl))⟩,
  ⟨11179, .support (SupportBatch22.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok40 (by rfl) (by rfl))⟩,
  ⟨11180, .support (SupportBatch22.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok40 (by rfl) (by rfl))⟩,
  ⟨11181, .support (SupportBatch22.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok40 (by rfl) (by rfl))⟩,
  ⟨11182, .support (SupportBatch22.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok41 (by rfl) (by rfl))⟩,
  ⟨11183, .support (SupportBatch22.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok41 (by rfl) (by rfl))⟩,
  ⟨11184, .support (SupportBatch22.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok41 (by rfl) (by rfl))⟩,
  ⟨11185, .support (SupportBatch22.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok41 (by rfl) (by rfl))⟩,
  ⟨11186, .support (SupportBatch22.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok42 (by rfl) (by rfl))⟩,
  ⟨11189, .support (SupportBatch22.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok42 (by rfl) (by rfl))⟩,
  ⟨11192, .support (SupportBatch22.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok42 (by rfl) (by rfl))⟩,
  ⟨11194, .support (SupportBatch22.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok42 (by rfl) (by rfl))⟩,
  ⟨11195, .support (SupportBatch22.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok43 (by rfl) (by rfl))⟩,
  ⟨11196, .support (SupportBatch22.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok43 (by rfl) (by rfl))⟩,
  ⟨11197, .support (SupportBatch22.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok43 (by rfl) (by rfl))⟩,
  ⟨11198, .support (SupportBatch22.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok43 (by rfl) (by rfl))⟩,
  ⟨11199, .support (SupportBatch22.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok44 (by rfl) (by rfl))⟩,
  ⟨11201, .support (SupportBatch22.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok44 (by rfl) (by rfl))⟩,
  ⟨11203, .support (SupportBatch22.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok44 (by rfl) (by rfl))⟩,
  ⟨11204, .support (SupportBatch22.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok44 (by rfl) (by rfl))⟩,
  ⟨11205, .support (SupportBatch22.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok45 (by rfl) (by rfl))⟩,
  ⟨11206, .support (SupportBatch22.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok45 (by rfl) (by rfl))⟩,
  ⟨11207, .support (SupportBatch22.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok45 (by rfl) (by rfl))⟩,
  ⟨11208, .support (SupportBatch22.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok45 (by rfl) (by rfl))⟩,
  ⟨11209, .positive (stress1Chunk_sound StressBatch1.ok11 11209 (by decide))⟩,
  ⟨11210, .support (SupportBatch22.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok46 (by rfl) (by rfl))⟩,
  ⟨11212, .support (SupportBatch22.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok46 (by rfl) (by rfl))⟩,
  ⟨11213, .support (SupportBatch22.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok46 (by rfl) (by rfl))⟩,
  ⟨11214, .support (SupportBatch22.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok46 (by rfl) (by rfl))⟩,
  ⟨11215, .support (SupportBatch22.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok47 (by rfl) (by rfl))⟩,
  ⟨11216, .positive (stress1Chunk_sound StressBatch1.ok11 11216 (by decide))⟩,
  ⟨11217, .support (SupportBatch22.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok47 (by rfl) (by rfl))⟩,
  ⟨11218, .support (SupportBatch22.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok47 (by rfl) (by rfl))⟩,
  ⟨11220, .support (SupportBatch22.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok48 (by rfl) (by rfl))⟩,
  ⟨11221, .support (SupportBatch22.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok48 (by rfl) (by rfl))⟩,
  ⟨11222, .support (SupportBatch22.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok48 (by rfl) (by rfl))⟩,
  ⟨11223, .support (SupportBatch22.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok48 (by rfl) (by rfl))⟩,
  ⟨11224, .support (SupportBatch22.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok49 (by rfl) (by rfl))⟩,
  ⟨11225, .support (SupportBatch22.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok49 (by rfl) (by rfl))⟩,
  ⟨11226, .support (SupportBatch22.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok49 (by rfl) (by rfl))⟩,
  ⟨11227, .support (SupportBatch22.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok49 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block68.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block68.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes68
