module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block38
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch10
public import LinePackings.Certificates.Cases.Order12.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes38
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2749, .support (SupportBatch9.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok48 (by rfl) (by rfl))⟩,
  ⟨2750, .support (SupportBatch9.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok48 (by rfl) (by rfl))⟩,
  ⟨2751, .support (SupportBatch9.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok48 (by rfl) (by rfl))⟩,
  ⟨2753, .support (SupportBatch9.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨2754, .support (SupportBatch9.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨2760, .support (SupportBatch9.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨2761, .support (SupportBatch9.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok49 (by rfl) (by rfl))⟩,
  ⟨2762, .support (SupportBatch10.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨2764, .support (SupportBatch10.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨2768, .support (SupportBatch10.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨2772, .support (SupportBatch10.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok0 (by rfl) (by rfl))⟩,
  ⟨2778, .support (SupportBatch10.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨2781, .support (SupportBatch10.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨2782, .support (SupportBatch10.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨2799, .support (SupportBatch10.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok1 (by rfl) (by rfl))⟩,
  ⟨2800, .support (SupportBatch10.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨2804, .support (SupportBatch10.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨2805, .support (SupportBatch10.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨2806, .support (SupportBatch10.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok2 (by rfl) (by rfl))⟩,
  ⟨2810, .support (SupportBatch10.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨2811, .support (SupportBatch10.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨2813, .support (SupportBatch10.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨2814, .support (SupportBatch10.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok3 (by rfl) (by rfl))⟩,
  ⟨2815, .support (SupportBatch10.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨2816, .support (SupportBatch10.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨2817, .support (SupportBatch10.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨2822, .support (SupportBatch10.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨2825, .support (SupportBatch10.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨2829, .support (SupportBatch10.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨2837, .support (SupportBatch10.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨2838, .support (SupportBatch10.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨2839, .support (SupportBatch10.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨2842, .support (SupportBatch10.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨2843, .support (SupportBatch10.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨2844, .support (SupportBatch10.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨2845, .support (SupportBatch10.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨2846, .support (SupportBatch10.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨2850, .support (SupportBatch10.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨2851, .support (SupportBatch10.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨2854, .support (SupportBatch10.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨2855, .support (SupportBatch10.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨2856, .support (SupportBatch10.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨2857, .support (SupportBatch10.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨2859, .support (SupportBatch10.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨2860, .support (SupportBatch10.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨2861, .support (SupportBatch10.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨2865, .support (SupportBatch10.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨2867, .support (SupportBatch10.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨2868, .support (SupportBatch10.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨2869, .support (SupportBatch10.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨2870, .support (SupportBatch10.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨2872, .support (SupportBatch10.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨2873, .support (SupportBatch10.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨2874, .support (SupportBatch10.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨2875, .support (SupportBatch10.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨2876, .support (SupportBatch10.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨2877, .support (SupportBatch10.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨2878, .support (SupportBatch10.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨2879, .support (SupportBatch10.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨2881, .support (SupportBatch10.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨2882, .support (SupportBatch10.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨2884, .support (SupportBatch10.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok13 (by rfl) (by rfl))⟩,
  ⟨2885, .support (SupportBatch10.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok13 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block38.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block38.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes38
