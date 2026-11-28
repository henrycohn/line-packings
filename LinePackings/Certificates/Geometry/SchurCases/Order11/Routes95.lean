module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block95
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch31

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes95
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨14864, .support (SupportBatch31.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok1 (by rfl) (by rfl))⟩,
  ⟨14866, .positive (stress1Chunk_sound StressBatch2.ok3 14866 (by decide))⟩,
  ⟨14867, .support (SupportBatch31.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok1 (by rfl) (by rfl))⟩,
  ⟨14868, .support (SupportBatch31.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok2 (by rfl) (by rfl))⟩,
  ⟨14869, .positive (stress1Chunk_sound StressBatch2.ok3 14869 (by decide))⟩,
  ⟨14870, .support (SupportBatch31.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok2 (by rfl) (by rfl))⟩,
  ⟨14871, .support (SupportBatch31.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok2 (by rfl) (by rfl))⟩,
  ⟨14872, .support (SupportBatch31.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok2 (by rfl) (by rfl))⟩,
  ⟨14873, .support (SupportBatch31.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok3 (by rfl) (by rfl))⟩,
  ⟨14874, .positive (stress1Chunk_sound StressBatch2.ok3 14874 (by decide))⟩,
  ⟨14877, .support (SupportBatch31.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok3 (by rfl) (by rfl))⟩,
  ⟨14879, .support (SupportBatch31.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok3 (by rfl) (by rfl))⟩,
  ⟨14880, .support (SupportBatch31.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok3 (by rfl) (by rfl))⟩,
  ⟨14881, .support (SupportBatch31.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok4 (by rfl) (by rfl))⟩,
  ⟨14882, .support (SupportBatch31.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok4 (by rfl) (by rfl))⟩,
  ⟨14883, .support (SupportBatch31.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok4 (by rfl) (by rfl))⟩,
  ⟨14886, .support (SupportBatch31.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok4 (by rfl) (by rfl))⟩,
  ⟨14887, .support (SupportBatch31.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok5 (by rfl) (by rfl))⟩,
  ⟨14888, .support (SupportBatch31.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok5 (by rfl) (by rfl))⟩,
  ⟨14889, .support (SupportBatch31.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok5 (by rfl) (by rfl))⟩,
  ⟨14890, .support (SupportBatch31.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok5 (by rfl) (by rfl))⟩,
  ⟨14891, .support (SupportBatch31.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok6 (by rfl) (by rfl))⟩,
  ⟨14892, .support (SupportBatch31.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok6 (by rfl) (by rfl))⟩,
  ⟨14893, .support (SupportBatch31.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok6 (by rfl) (by rfl))⟩,
  ⟨14894, .support (SupportBatch31.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok6 (by rfl) (by rfl))⟩,
  ⟨14900, .support (SupportBatch31.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok7 (by rfl) (by rfl))⟩,
  ⟨14901, .support (SupportBatch31.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok7 (by rfl) (by rfl))⟩,
  ⟨14902, .support (SupportBatch31.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok7 (by rfl) (by rfl))⟩,
  ⟨14905, .support (SupportBatch31.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok7 (by rfl) (by rfl))⟩,
  ⟨14906, .support (SupportBatch31.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok8 (by rfl) (by rfl))⟩,
  ⟨14910, .support (SupportBatch31.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok8 (by rfl) (by rfl))⟩,
  ⟨14911, .support (SupportBatch31.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok8 (by rfl) (by rfl))⟩,
  ⟨14912, .support (SupportBatch31.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok8 (by rfl) (by rfl))⟩,
  ⟨14920, .support (SupportBatch31.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok9 (by rfl) (by rfl))⟩,
  ⟨14951, .support (SupportBatch31.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok9 (by rfl) (by rfl))⟩,
  ⟨14952, .support (SupportBatch31.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok9 (by rfl) (by rfl))⟩,
  ⟨14957, .support (SupportBatch31.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok10 (by rfl) (by rfl))⟩,
  ⟨14959, .support (SupportBatch31.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok10 (by rfl) (by rfl))⟩,
  ⟨14961, .support (SupportBatch31.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok10 (by rfl) (by rfl))⟩,
  ⟨14965, .support (SupportBatch31.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok10 (by rfl) (by rfl))⟩,
  ⟨14966, .support (SupportBatch31.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok11 (by rfl) (by rfl))⟩,
  ⟨14967, .support (SupportBatch31.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok11 (by rfl) (by rfl))⟩,
  ⟨14968, .support (SupportBatch31.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok11 (by rfl) (by rfl))⟩,
  ⟨14971, .support (SupportBatch31.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok11 (by rfl) (by rfl))⟩,
  ⟨14973, .support (SupportBatch31.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok12 (by rfl) (by rfl))⟩,
  ⟨14975, .support (SupportBatch31.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok12 (by rfl) (by rfl))⟩,
  ⟨14976, .support (SupportBatch31.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok12 (by rfl) (by rfl))⟩,
  ⟨14978, .support (SupportBatch31.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok12 (by rfl) (by rfl))⟩,
  ⟨14979, .support (SupportBatch31.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok13 (by rfl) (by rfl))⟩,
  ⟨14989, .support (SupportBatch31.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok13 (by rfl) (by rfl))⟩,
  ⟨14991, .support (SupportBatch31.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok13 (by rfl) (by rfl))⟩,
  ⟨14992, .support (SupportBatch31.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok13 (by rfl) (by rfl))⟩,
  ⟨14998, .support (SupportBatch31.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok14 (by rfl) (by rfl))⟩,
  ⟨14999, .positive (stress1Chunk_sound StressBatch2.ok4 14999 (by decide))⟩,
  ⟨15000, .positive (stress1Chunk_sound StressBatch2.ok4 15000 (by decide))⟩,
  ⟨15003, .support (SupportBatch31.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok14 (by rfl) (by rfl))⟩,
  ⟨15004, .support (SupportBatch31.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok14 (by rfl) (by rfl))⟩,
  ⟨15007, .support (SupportBatch31.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok15 (by rfl) (by rfl))⟩,
  ⟨15017, .support (SupportBatch31.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok15 (by rfl) (by rfl))⟩,
  ⟨15021, .support (SupportBatch31.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok15 (by rfl) (by rfl))⟩,
  ⟨15024, .support (SupportBatch31.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok15 (by rfl) (by rfl))⟩,
  ⟨15025, .support (SupportBatch31.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok16 (by rfl) (by rfl))⟩,
  ⟨15029, .support (SupportBatch31.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok16 (by rfl) (by rfl))⟩,
  ⟨15038, .support (SupportBatch31.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok16 (by rfl) (by rfl))⟩,
  ⟨15039, .support (SupportBatch31.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok16 (by rfl) (by rfl))⟩,
  ⟨15043, .support (SupportBatch31.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok17 (by rfl) (by rfl))⟩,
  ⟨15045, .support (SupportBatch31.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok17 (by rfl) (by rfl))⟩,
  ⟨15047, .support (SupportBatch31.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok17 (by rfl) (by rfl))⟩,
  ⟨15048, .support (SupportBatch31.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok17 (by rfl) (by rfl))⟩,
  ⟨15049, .support (SupportBatch31.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok18 (by rfl) (by rfl))⟩,
  ⟨15051, .support (SupportBatch31.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok18 (by rfl) (by rfl))⟩,
  ⟨15052, .support (SupportBatch31.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok18 (by rfl) (by rfl))⟩,
  ⟨15054, .support (SupportBatch31.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch31.ok18 (by rfl) (by rfl))⟩,
  ⟨15056, .support (SupportBatch31.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch31.ok19 (by rfl) (by rfl))⟩,
  ⟨15058, .support (SupportBatch31.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch31.ok19 (by rfl) (by rfl))⟩,
  ⟨15059, .support (SupportBatch31.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch31.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block95.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block95.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes95
