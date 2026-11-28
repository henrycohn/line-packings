module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block55
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch18
public import LinePackings.Certificates.Cases.Order11.SupportBatch19

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes55
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10047, .support (SupportBatch18.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok43 (by rfl) (by rfl))⟩,
  ⟨10048, .support (SupportBatch18.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok43 (by rfl) (by rfl))⟩,
  ⟨10049, .support (SupportBatch18.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok43 (by rfl) (by rfl))⟩,
  ⟨10051, .support (SupportBatch18.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok44 (by rfl) (by rfl))⟩,
  ⟨10053, .support (SupportBatch18.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok44 (by rfl) (by rfl))⟩,
  ⟨10057, .support (SupportBatch18.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok44 (by rfl) (by rfl))⟩,
  ⟨10059, .support (SupportBatch18.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok45 (by rfl) (by rfl))⟩,
  ⟨10060, .support (SupportBatch18.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok45 (by rfl) (by rfl))⟩,
  ⟨10062, .support (SupportBatch18.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok45 (by rfl) (by rfl))⟩,
  ⟨10063, .support (SupportBatch18.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok45 (by rfl) (by rfl))⟩,
  ⟨10064, .support (SupportBatch18.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok46 (by rfl) (by rfl))⟩,
  ⟨10066, .support (SupportBatch18.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok46 (by rfl) (by rfl))⟩,
  ⟨10067, .support (SupportBatch18.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok46 (by rfl) (by rfl))⟩,
  ⟨10069, .support (SupportBatch18.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok46 (by rfl) (by rfl))⟩,
  ⟨10071, .support (SupportBatch18.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok47 (by rfl) (by rfl))⟩,
  ⟨10073, .support (SupportBatch18.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok47 (by rfl) (by rfl))⟩,
  ⟨10074, .support (SupportBatch18.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok47 (by rfl) (by rfl))⟩,
  ⟨10075, .support (SupportBatch18.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok47 (by rfl) (by rfl))⟩,
  ⟨10076, .support (SupportBatch18.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok48 (by rfl) (by rfl))⟩,
  ⟨10079, .support (SupportBatch18.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok48 (by rfl) (by rfl))⟩,
  ⟨10080, .support (SupportBatch18.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok48 (by rfl) (by rfl))⟩,
  ⟨10081, .support (SupportBatch18.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok48 (by rfl) (by rfl))⟩,
  ⟨10084, .support (SupportBatch18.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok49 (by rfl) (by rfl))⟩,
  ⟨10090, .support (SupportBatch18.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok49 (by rfl) (by rfl))⟩,
  ⟨10091, .support (SupportBatch18.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok49 (by rfl) (by rfl))⟩,
  ⟨10092, .support (SupportBatch18.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok49 (by rfl) (by rfl))⟩,
  ⟨10093, .support (SupportBatch19.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok0 (by rfl) (by rfl))⟩,
  ⟨10094, .support (SupportBatch19.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok0 (by rfl) (by rfl))⟩,
  ⟨10096, .support (SupportBatch19.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok0 (by rfl) (by rfl))⟩,
  ⟨10097, .support (SupportBatch19.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok0 (by rfl) (by rfl))⟩,
  ⟨10098, .support (SupportBatch19.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok1 (by rfl) (by rfl))⟩,
  ⟨10099, .support (SupportBatch19.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok1 (by rfl) (by rfl))⟩,
  ⟨10103, .support (SupportBatch19.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok1 (by rfl) (by rfl))⟩,
  ⟨10104, .support (SupportBatch19.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok1 (by rfl) (by rfl))⟩,
  ⟨10105, .support (SupportBatch19.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok2 (by rfl) (by rfl))⟩,
  ⟨10113, .support (SupportBatch19.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok2 (by rfl) (by rfl))⟩,
  ⟨10114, .support (SupportBatch19.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok2 (by rfl) (by rfl))⟩,
  ⟨10115, .support (SupportBatch19.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok3 (by rfl) (by rfl))⟩,
  ⟨10117, .support (SupportBatch19.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok3 (by rfl) (by rfl))⟩,
  ⟨10118, .support (SupportBatch19.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok3 (by rfl) (by rfl))⟩,
  ⟨10120, .support (SupportBatch19.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok3 (by rfl) (by rfl))⟩,
  ⟨10121, .support (SupportBatch19.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok4 (by rfl) (by rfl))⟩,
  ⟨10126, .support (SupportBatch19.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok4 (by rfl) (by rfl))⟩,
  ⟨10128, .support (SupportBatch19.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok4 (by rfl) (by rfl))⟩,
  ⟨10130, .support (SupportBatch19.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok5 (by rfl) (by rfl))⟩,
  ⟨10135, .support (SupportBatch19.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok5 (by rfl) (by rfl))⟩,
  ⟨10136, .support (SupportBatch19.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok5 (by rfl) (by rfl))⟩,
  ⟨10138, .support (SupportBatch19.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok6 (by rfl) (by rfl))⟩,
  ⟨10139, .support (SupportBatch19.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok6 (by rfl) (by rfl))⟩,
  ⟨10142, .support (SupportBatch19.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok6 (by rfl) (by rfl))⟩,
  ⟨10144, .support (SupportBatch19.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok7 (by rfl) (by rfl))⟩,
  ⟨10145, .support (SupportBatch19.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok7 (by rfl) (by rfl))⟩,
  ⟨10150, .support (SupportBatch19.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok8 (by rfl) (by rfl))⟩,
  ⟨10151, .support (SupportBatch19.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok8 (by rfl) (by rfl))⟩,
  ⟨10152, .support (SupportBatch19.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok8 (by rfl) (by rfl))⟩,
  ⟨10154, .support (SupportBatch19.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok9 (by rfl) (by rfl))⟩,
  ⟨10159, .support (SupportBatch19.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok9 (by rfl) (by rfl))⟩,
  ⟨10160, .support (SupportBatch19.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok9 (by rfl) (by rfl))⟩,
  ⟨10161, .support (SupportBatch19.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok10 (by rfl) (by rfl))⟩,
  ⟨10162, .support (SupportBatch19.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok10 (by rfl) (by rfl))⟩,
  ⟨10166, .support (SupportBatch19.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok10 (by rfl) (by rfl))⟩,
  ⟨10167, .support (SupportBatch19.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok10 (by rfl) (by rfl))⟩,
  ⟨10168, .support (SupportBatch19.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block55.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block55.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes55
