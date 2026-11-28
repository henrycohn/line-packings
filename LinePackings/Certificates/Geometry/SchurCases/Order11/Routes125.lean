module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block125
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch38
public import LinePackings.Certificates.Cases.Order11.SupportBatch39

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes125
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17305, .support (SupportBatch38.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok39 (by rfl) (by rfl))⟩,
  ⟨17306, .support (SupportBatch38.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok39 (by rfl) (by rfl))⟩,
  ⟨17307, .support (SupportBatch38.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok39 (by rfl) (by rfl))⟩,
  ⟨17308, .support (SupportBatch38.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok39 (by rfl) (by rfl))⟩,
  ⟨17309, .support (SupportBatch38.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok40 (by rfl) (by rfl))⟩,
  ⟨17310, .support (SupportBatch38.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok40 (by rfl) (by rfl))⟩,
  ⟨17311, .support (SupportBatch38.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok40 (by rfl) (by rfl))⟩,
  ⟨17312, .support (SupportBatch38.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok40 (by rfl) (by rfl))⟩,
  ⟨17313, .support (SupportBatch38.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok41 (by rfl) (by rfl))⟩,
  ⟨17314, .support (SupportBatch38.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok41 (by rfl) (by rfl))⟩,
  ⟨17315, .support (SupportBatch38.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok41 (by rfl) (by rfl))⟩,
  ⟨17316, .support (SupportBatch38.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok41 (by rfl) (by rfl))⟩,
  ⟨17317, .support (SupportBatch38.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok42 (by rfl) (by rfl))⟩,
  ⟨17318, .support (SupportBatch38.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok42 (by rfl) (by rfl))⟩,
  ⟨17319, .support (SupportBatch38.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok42 (by rfl) (by rfl))⟩,
  ⟨17320, .support (SupportBatch38.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok42 (by rfl) (by rfl))⟩,
  ⟨17321, .support (SupportBatch38.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok43 (by rfl) (by rfl))⟩,
  ⟨17322, .support (SupportBatch38.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok43 (by rfl) (by rfl))⟩,
  ⟨17323, .support (SupportBatch38.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok43 (by rfl) (by rfl))⟩,
  ⟨17324, .support (SupportBatch38.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok43 (by rfl) (by rfl))⟩,
  ⟨17325, .support (SupportBatch38.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok44 (by rfl) (by rfl))⟩,
  ⟨17326, .support (SupportBatch38.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok44 (by rfl) (by rfl))⟩,
  ⟨17327, .support (SupportBatch38.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok44 (by rfl) (by rfl))⟩,
  ⟨17329, .support (SupportBatch38.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok44 (by rfl) (by rfl))⟩,
  ⟨17330, .support (SupportBatch38.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok45 (by rfl) (by rfl))⟩,
  ⟨17331, .support (SupportBatch38.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok45 (by rfl) (by rfl))⟩,
  ⟨17332, .support (SupportBatch38.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok45 (by rfl) (by rfl))⟩,
  ⟨17333, .support (SupportBatch38.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok45 (by rfl) (by rfl))⟩,
  ⟨17336, .support (SupportBatch38.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok46 (by rfl) (by rfl))⟩,
  ⟨17337, .support (SupportBatch38.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok46 (by rfl) (by rfl))⟩,
  ⟨17338, .support (SupportBatch38.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok46 (by rfl) (by rfl))⟩,
  ⟨17339, .support (SupportBatch38.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok46 (by rfl) (by rfl))⟩,
  ⟨17342, .support (SupportBatch38.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok47 (by rfl) (by rfl))⟩,
  ⟨17343, .support (SupportBatch38.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok47 (by rfl) (by rfl))⟩,
  ⟨17344, .support (SupportBatch38.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok47 (by rfl) (by rfl))⟩,
  ⟨17347, .support (SupportBatch38.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok47 (by rfl) (by rfl))⟩,
  ⟨17348, .support (SupportBatch38.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok48 (by rfl) (by rfl))⟩,
  ⟨17349, .support (SupportBatch38.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok48 (by rfl) (by rfl))⟩,
  ⟨17350, .support (SupportBatch38.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok48 (by rfl) (by rfl))⟩,
  ⟨17351, .support (SupportBatch38.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok48 (by rfl) (by rfl))⟩,
  ⟨17353, .support (SupportBatch38.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok49 (by rfl) (by rfl))⟩,
  ⟨17354, .support (SupportBatch38.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok49 (by rfl) (by rfl))⟩,
  ⟨17355, .support (SupportBatch38.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok49 (by rfl) (by rfl))⟩,
  ⟨17356, .support (SupportBatch38.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok49 (by rfl) (by rfl))⟩,
  ⟨17357, .support (SupportBatch39.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok0 (by rfl) (by rfl))⟩,
  ⟨17359, .support (SupportBatch39.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok0 (by rfl) (by rfl))⟩,
  ⟨17361, .support (SupportBatch39.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok0 (by rfl) (by rfl))⟩,
  ⟨17362, .support (SupportBatch39.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok0 (by rfl) (by rfl))⟩,
  ⟨17363, .support (SupportBatch39.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok1 (by rfl) (by rfl))⟩,
  ⟨17364, .support (SupportBatch39.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok1 (by rfl) (by rfl))⟩,
  ⟨17365, .support (SupportBatch39.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok1 (by rfl) (by rfl))⟩,
  ⟨17366, .support (SupportBatch39.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok1 (by rfl) (by rfl))⟩,
  ⟨17367, .support (SupportBatch39.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok2 (by rfl) (by rfl))⟩,
  ⟨17368, .support (SupportBatch39.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok2 (by rfl) (by rfl))⟩,
  ⟨17369, .support (SupportBatch39.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok2 (by rfl) (by rfl))⟩,
  ⟨17370, .support (SupportBatch39.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok2 (by rfl) (by rfl))⟩,
  ⟨17371, .support (SupportBatch39.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok3 (by rfl) (by rfl))⟩,
  ⟨17372, .support (SupportBatch39.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok3 (by rfl) (by rfl))⟩,
  ⟨17373, .support (SupportBatch39.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok3 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block125.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block125.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes125
