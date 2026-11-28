module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block45
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch15
public import LinePackings.Certificates.Cases.Order11.SupportBatch16

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes45
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨8232, .support (SupportBatch15.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok38 (by rfl) (by rfl))⟩,
  ⟨8233, .support (SupportBatch15.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok38 (by rfl) (by rfl))⟩,
  ⟨8234, .support (SupportBatch15.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok38 (by rfl) (by rfl))⟩,
  ⟨8235, .support (SupportBatch15.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok38 (by rfl) (by rfl))⟩,
  ⟨8236, .support (SupportBatch15.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok39 (by rfl) (by rfl))⟩,
  ⟨8237, .support (SupportBatch15.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok39 (by rfl) (by rfl))⟩,
  ⟨8238, .support (SupportBatch15.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok39 (by rfl) (by rfl))⟩,
  ⟨8239, .support (SupportBatch15.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok39 (by rfl) (by rfl))⟩,
  ⟨8240, .support (SupportBatch15.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok40 (by rfl) (by rfl))⟩,
  ⟨8241, .support (SupportBatch15.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok40 (by rfl) (by rfl))⟩,
  ⟨8242, .support (SupportBatch15.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok40 (by rfl) (by rfl))⟩,
  ⟨8244, .support (SupportBatch15.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok40 (by rfl) (by rfl))⟩,
  ⟨8245, .support (SupportBatch15.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok41 (by rfl) (by rfl))⟩,
  ⟨8246, .support (SupportBatch15.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok41 (by rfl) (by rfl))⟩,
  ⟨8247, .support (SupportBatch15.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok41 (by rfl) (by rfl))⟩,
  ⟨8248, .support (SupportBatch15.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok41 (by rfl) (by rfl))⟩,
  ⟨8249, .positive (stress1Chunk_sound StressBatch1.ok7 8249 (by decide))⟩,
  ⟨8250, .support (SupportBatch15.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok42 (by rfl) (by rfl))⟩,
  ⟨8251, .support (SupportBatch15.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok42 (by rfl) (by rfl))⟩,
  ⟨8252, .support (SupportBatch15.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok42 (by rfl) (by rfl))⟩,
  ⟨8258, .support (SupportBatch15.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok42 (by rfl) (by rfl))⟩,
  ⟨8259, .support (SupportBatch15.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok43 (by rfl) (by rfl))⟩,
  ⟨8291, .support (SupportBatch15.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok43 (by rfl) (by rfl))⟩,
  ⟨8294, .support (SupportBatch15.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok43 (by rfl) (by rfl))⟩,
  ⟨8295, .support (SupportBatch15.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok43 (by rfl) (by rfl))⟩,
  ⟨8296, .support (SupportBatch15.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok44 (by rfl) (by rfl))⟩,
  ⟨8297, .support (SupportBatch15.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok44 (by rfl) (by rfl))⟩,
  ⟨8298, .support (SupportBatch15.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok44 (by rfl) (by rfl))⟩,
  ⟨8299, .support (SupportBatch15.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok44 (by rfl) (by rfl))⟩,
  ⟨8300, .support (SupportBatch15.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok45 (by rfl) (by rfl))⟩,
  ⟨8301, .support (SupportBatch15.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok45 (by rfl) (by rfl))⟩,
  ⟨8302, .support (SupportBatch15.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok45 (by rfl) (by rfl))⟩,
  ⟨8303, .support (SupportBatch15.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok45 (by rfl) (by rfl))⟩,
  ⟨8304, .support (SupportBatch15.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok46 (by rfl) (by rfl))⟩,
  ⟨8305, .support (SupportBatch15.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok46 (by rfl) (by rfl))⟩,
  ⟨8306, .support (SupportBatch15.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok46 (by rfl) (by rfl))⟩,
  ⟨8307, .support (SupportBatch15.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok46 (by rfl) (by rfl))⟩,
  ⟨8308, .support (SupportBatch15.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok47 (by rfl) (by rfl))⟩,
  ⟨8309, .support (SupportBatch15.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok47 (by rfl) (by rfl))⟩,
  ⟨8310, .support (SupportBatch15.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok47 (by rfl) (by rfl))⟩,
  ⟨8311, .support (SupportBatch15.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok47 (by rfl) (by rfl))⟩,
  ⟨8312, .support (SupportBatch15.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok48 (by rfl) (by rfl))⟩,
  ⟨8313, .support (SupportBatch15.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok48 (by rfl) (by rfl))⟩,
  ⟨8315, .support (SupportBatch15.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok48 (by rfl) (by rfl))⟩,
  ⟨8316, .support (SupportBatch15.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch15.ok48 (by rfl) (by rfl))⟩,
  ⟨8317, .support (SupportBatch15.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch15.ok49 (by rfl) (by rfl))⟩,
  ⟨8318, .support (SupportBatch15.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch15.ok49 (by rfl) (by rfl))⟩,
  ⟨8320, .support (SupportBatch15.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch15.ok49 (by rfl) (by rfl))⟩,
  ⟨8321, .support (SupportBatch16.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok0 (by rfl) (by rfl))⟩,
  ⟨8322, .support (SupportBatch16.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok0 (by rfl) (by rfl))⟩,
  ⟨8324, .support (SupportBatch16.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok0 (by rfl) (by rfl))⟩,
  ⟨8325, .support (SupportBatch16.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok0 (by rfl) (by rfl))⟩,
  ⟨8326, .positive (stress1Chunk_sound StressBatch1.ok7 8326 (by decide))⟩,
  ⟨8327, .support (SupportBatch16.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok1 (by rfl) (by rfl))⟩,
  ⟨8328, .support (SupportBatch16.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok1 (by rfl) (by rfl))⟩,
  ⟨8329, .support (SupportBatch16.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok1 (by rfl) (by rfl))⟩,
  ⟨8331, .support (SupportBatch16.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok1 (by rfl) (by rfl))⟩,
  ⟨8332, .support (SupportBatch16.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok2 (by rfl) (by rfl))⟩,
  ⟨8333, .support (SupportBatch16.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok2 (by rfl) (by rfl))⟩,
  ⟨8335, .support (SupportBatch16.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok2 (by rfl) (by rfl))⟩,
  ⟨8336, .positive (stress1Chunk_sound StressBatch1.ok7 8336 (by decide))⟩,
  ⟨8337, .support (SupportBatch16.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok2 (by rfl) (by rfl))⟩,
  ⟨8338, .support (SupportBatch16.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok3 (by rfl) (by rfl))⟩,
  ⟨8340, .support (SupportBatch16.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok3 (by rfl) (by rfl))⟩,
  ⟨8341, .support (SupportBatch16.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok3 (by rfl) (by rfl))⟩,
  ⟨8342, .support (SupportBatch16.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok3 (by rfl) (by rfl))⟩,
  ⟨8344, .support (SupportBatch16.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok4 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block45.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block45.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes45
