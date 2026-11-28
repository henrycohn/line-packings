module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block39
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes39
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2886, .support (SupportBatch10.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨2887, .support (SupportBatch10.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨2888, .support (SupportBatch10.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨2889, .support (SupportBatch10.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok14 (by rfl) (by rfl))⟩,
  ⟨2890, .support (SupportBatch10.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨2891, .support (SupportBatch10.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨2892, .support (SupportBatch10.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨2893, .support (SupportBatch10.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok15 (by rfl) (by rfl))⟩,
  ⟨2894, .support (SupportBatch10.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨2895, .support (SupportBatch10.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨2896, .support (SupportBatch10.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨2897, .support (SupportBatch10.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok16 (by rfl) (by rfl))⟩,
  ⟨2898, .support (SupportBatch10.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨2899, .support (SupportBatch10.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨2900, .support (SupportBatch10.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨2901, .support (SupportBatch10.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok17 (by rfl) (by rfl))⟩,
  ⟨2902, .support (SupportBatch10.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨2903, .support (SupportBatch10.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨2904, .support (SupportBatch10.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨2905, .support (SupportBatch10.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok18 (by rfl) (by rfl))⟩,
  ⟨2907, .support (SupportBatch10.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨2908, .support (SupportBatch10.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨2909, .support (SupportBatch10.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨2911, .support (SupportBatch10.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok19 (by rfl) (by rfl))⟩,
  ⟨2912, .support (SupportBatch10.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨2913, .support (SupportBatch10.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨2914, .support (SupportBatch10.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨2916, .support (SupportBatch10.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok20 (by rfl) (by rfl))⟩,
  ⟨2918, .support (SupportBatch10.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨2921, .support (SupportBatch10.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨2922, .support (SupportBatch10.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨2924, .support (SupportBatch10.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok21 (by rfl) (by rfl))⟩,
  ⟨2926, .support (SupportBatch10.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨2927, .support (SupportBatch10.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨2928, .support (SupportBatch10.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨2929, .support (SupportBatch10.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok22 (by rfl) (by rfl))⟩,
  ⟨2930, .support (SupportBatch10.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨2931, .support (SupportBatch10.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨2932, .support (SupportBatch10.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨2933, .support (SupportBatch10.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok23 (by rfl) (by rfl))⟩,
  ⟨2934, .support (SupportBatch10.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨2937, .support (SupportBatch10.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨2938, .support (SupportBatch10.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨2939, .support (SupportBatch10.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok24 (by rfl) (by rfl))⟩,
  ⟨2940, .support (SupportBatch10.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨2941, .support (SupportBatch10.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨2942, .support (SupportBatch10.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨2943, .support (SupportBatch10.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok25 (by rfl) (by rfl))⟩,
  ⟨2944, .support (SupportBatch10.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨2945, .support (SupportBatch10.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨2946, .support (SupportBatch10.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨2947, .support (SupportBatch10.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok26 (by rfl) (by rfl))⟩,
  ⟨2948, .support (SupportBatch10.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨2949, .support (SupportBatch10.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨2951, .support (SupportBatch10.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨2952, .support (SupportBatch10.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok27 (by rfl) (by rfl))⟩,
  ⟨2953, .support (SupportBatch10.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok28 (by rfl) (by rfl))⟩,
  ⟨2954, .support (SupportBatch10.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block39.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block39.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes39
