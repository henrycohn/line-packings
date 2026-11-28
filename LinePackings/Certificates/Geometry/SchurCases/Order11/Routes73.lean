module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block73
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch24

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes73
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11521, .support (SupportBatch24.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok1 (by rfl) (by rfl))⟩,
  ⟨11524, .support (SupportBatch24.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok1 (by rfl) (by rfl))⟩,
  ⟨11525, .support (SupportBatch24.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok2 (by rfl) (by rfl))⟩,
  ⟨11527, .support (SupportBatch24.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok2 (by rfl) (by rfl))⟩,
  ⟨11528, .support (SupportBatch24.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok2 (by rfl) (by rfl))⟩,
  ⟨11537, .support (SupportBatch24.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok2 (by rfl) (by rfl))⟩,
  ⟨11540, .support (SupportBatch24.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok3 (by rfl) (by rfl))⟩,
  ⟨11541, .support (SupportBatch24.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok3 (by rfl) (by rfl))⟩,
  ⟨11542, .support (SupportBatch24.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok3 (by rfl) (by rfl))⟩,
  ⟨11543, .support (SupportBatch24.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok3 (by rfl) (by rfl))⟩,
  ⟨11544, .support (SupportBatch24.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok4 (by rfl) (by rfl))⟩,
  ⟨11545, .support (SupportBatch24.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok4 (by rfl) (by rfl))⟩,
  ⟨11546, .support (SupportBatch24.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok4 (by rfl) (by rfl))⟩,
  ⟨11549, .support (SupportBatch24.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok4 (by rfl) (by rfl))⟩,
  ⟨11550, .support (SupportBatch24.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok5 (by rfl) (by rfl))⟩,
  ⟨11551, .support (SupportBatch24.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok5 (by rfl) (by rfl))⟩,
  ⟨11552, .support (SupportBatch24.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok5 (by rfl) (by rfl))⟩,
  ⟨11557, .support (SupportBatch24.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok5 (by rfl) (by rfl))⟩,
  ⟨11561, .support (SupportBatch24.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok6 (by rfl) (by rfl))⟩,
  ⟨11563, .support (SupportBatch24.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok6 (by rfl) (by rfl))⟩,
  ⟨11564, .support (SupportBatch24.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok6 (by rfl) (by rfl))⟩,
  ⟨11565, .support (SupportBatch24.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok6 (by rfl) (by rfl))⟩,
  ⟨11566, .support (SupportBatch24.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok7 (by rfl) (by rfl))⟩,
  ⟨11567, .support (SupportBatch24.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok7 (by rfl) (by rfl))⟩,
  ⟨11568, .support (SupportBatch24.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok7 (by rfl) (by rfl))⟩,
  ⟨11569, .support (SupportBatch24.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok7 (by rfl) (by rfl))⟩,
  ⟨11570, .support (SupportBatch24.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok8 (by rfl) (by rfl))⟩,
  ⟨11573, .support (SupportBatch24.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok8 (by rfl) (by rfl))⟩,
  ⟨11574, .support (SupportBatch24.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok8 (by rfl) (by rfl))⟩,
  ⟨11575, .support (SupportBatch24.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok8 (by rfl) (by rfl))⟩,
  ⟨11576, .support (SupportBatch24.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok9 (by rfl) (by rfl))⟩,
  ⟨11577, .support (SupportBatch24.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok9 (by rfl) (by rfl))⟩,
  ⟨11579, .support (SupportBatch24.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok9 (by rfl) (by rfl))⟩,
  ⟨11580, .support (SupportBatch24.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok9 (by rfl) (by rfl))⟩,
  ⟨11581, .support (SupportBatch24.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok10 (by rfl) (by rfl))⟩,
  ⟨11582, .support (SupportBatch24.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok10 (by rfl) (by rfl))⟩,
  ⟨11583, .support (SupportBatch24.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok10 (by rfl) (by rfl))⟩,
  ⟨11584, .support (SupportBatch24.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok10 (by rfl) (by rfl))⟩,
  ⟨11585, .support (SupportBatch24.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok11 (by rfl) (by rfl))⟩,
  ⟨11586, .support (SupportBatch24.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok11 (by rfl) (by rfl))⟩,
  ⟨11587, .support (SupportBatch24.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok11 (by rfl) (by rfl))⟩,
  ⟨11588, .support (SupportBatch24.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok11 (by rfl) (by rfl))⟩,
  ⟨11589, .support (SupportBatch24.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok12 (by rfl) (by rfl))⟩,
  ⟨11590, .support (SupportBatch24.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok12 (by rfl) (by rfl))⟩,
  ⟨11591, .support (SupportBatch24.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok12 (by rfl) (by rfl))⟩,
  ⟨11592, .support (SupportBatch24.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok12 (by rfl) (by rfl))⟩,
  ⟨11593, .support (SupportBatch24.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block73.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block73.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes73
