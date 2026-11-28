module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block168
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch48
public import LinePackings.Certificates.Cases.Order11.SupportBatch49

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes168
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24290, .support (SupportBatch48.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok47 (by rfl) (by rfl))⟩,
  ⟨24291, .support (SupportBatch48.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok48 (by rfl) (by rfl))⟩,
  ⟨24293, .support (SupportBatch48.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok48 (by rfl) (by rfl))⟩,
  ⟨24294, .support (SupportBatch48.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok48 (by rfl) (by rfl))⟩,
  ⟨24295, .support (SupportBatch48.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok49 (by rfl) (by rfl))⟩,
  ⟨24298, .support (SupportBatch48.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok49 (by rfl) (by rfl))⟩,
  ⟨24299, .support (SupportBatch48.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok49 (by rfl) (by rfl))⟩,
  ⟨24300, .support (SupportBatch48.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok49 (by rfl) (by rfl))⟩,
  ⟨24301, .support (SupportBatch49.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok0 (by rfl) (by rfl))⟩,
  ⟨24302, .support (SupportBatch49.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok0 (by rfl) (by rfl))⟩,
  ⟨24305, .support (SupportBatch49.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok0 (by rfl) (by rfl))⟩,
  ⟨24306, .support (SupportBatch49.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok0 (by rfl) (by rfl))⟩,
  ⟨24307, .support (SupportBatch49.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok1 (by rfl) (by rfl))⟩,
  ⟨24308, .support (SupportBatch49.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok1 (by rfl) (by rfl))⟩,
  ⟨24309, .support (SupportBatch49.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok1 (by rfl) (by rfl))⟩,
  ⟨24310, .support (SupportBatch49.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok1 (by rfl) (by rfl))⟩,
  ⟨24311, .support (SupportBatch49.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok2 (by rfl) (by rfl))⟩,
  ⟨24312, .support (SupportBatch49.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok2 (by rfl) (by rfl))⟩,
  ⟨24313, .support (SupportBatch49.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok2 (by rfl) (by rfl))⟩,
  ⟨24314, .support (SupportBatch49.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok2 (by rfl) (by rfl))⟩,
  ⟨24315, .support (SupportBatch49.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok3 (by rfl) (by rfl))⟩,
  ⟨24316, .support (SupportBatch49.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok3 (by rfl) (by rfl))⟩,
  ⟨24318, .support (SupportBatch49.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok3 (by rfl) (by rfl))⟩,
  ⟨24319, .support (SupportBatch49.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok3 (by rfl) (by rfl))⟩,
  ⟨24320, .support (SupportBatch49.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok4 (by rfl) (by rfl))⟩,
  ⟨24322, .support (SupportBatch49.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok4 (by rfl) (by rfl))⟩,
  ⟨24323, .support (SupportBatch49.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok4 (by rfl) (by rfl))⟩,
  ⟨24324, .support (SupportBatch49.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok4 (by rfl) (by rfl))⟩,
  ⟨24325, .support (SupportBatch49.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok5 (by rfl) (by rfl))⟩,
  ⟨24327, .support (SupportBatch49.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok5 (by rfl) (by rfl))⟩,
  ⟨24328, .support (SupportBatch49.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok5 (by rfl) (by rfl))⟩,
  ⟨24329, .support (SupportBatch49.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok6 (by rfl) (by rfl))⟩,
  ⟨24330, .support (SupportBatch49.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok6 (by rfl) (by rfl))⟩,
  ⟨24331, .support (SupportBatch49.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok6 (by rfl) (by rfl))⟩,
  ⟨24333, .support (SupportBatch49.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok6 (by rfl) (by rfl))⟩,
  ⟨24334, .support (SupportBatch49.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok7 (by rfl) (by rfl))⟩,
  ⟨24335, .support (SupportBatch49.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok7 (by rfl) (by rfl))⟩,
  ⟨24336, .support (SupportBatch49.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok7 (by rfl) (by rfl))⟩,
  ⟨24340, .support (SupportBatch49.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok8 (by rfl) (by rfl))⟩,
  ⟨24342, .support (SupportBatch49.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok8 (by rfl) (by rfl))⟩,
  ⟨24343, .support (SupportBatch49.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok8 (by rfl) (by rfl))⟩,
  ⟨24344, .support (SupportBatch49.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok8 (by rfl) (by rfl))⟩,
  ⟨24346, .support (SupportBatch49.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok9 (by rfl) (by rfl))⟩,
  ⟨24348, .support (SupportBatch49.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok9 (by rfl) (by rfl))⟩,
  ⟨24353, .support (SupportBatch49.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok9 (by rfl) (by rfl))⟩,
  ⟨24364, .support (SupportBatch49.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block168.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block168.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes168
