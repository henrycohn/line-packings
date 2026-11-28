module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block35
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch9

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes35
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2605, .support (SupportBatch9.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨2606, .support (SupportBatch9.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨2607, .support (SupportBatch9.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨2608, .support (SupportBatch9.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok16 (by rfl) (by rfl))⟩,
  ⟨2609, .support (SupportBatch9.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨2610, .support (SupportBatch9.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨2612, .support (SupportBatch9.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨2613, .support (SupportBatch9.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok17 (by rfl) (by rfl))⟩,
  ⟨2614, .support (SupportBatch9.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨2615, .support (SupportBatch9.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨2617, .support (SupportBatch9.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨2618, .support (SupportBatch9.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok18 (by rfl) (by rfl))⟩,
  ⟨2619, .support (SupportBatch9.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨2620, .support (SupportBatch9.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨2621, .support (SupportBatch9.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨2622, .positive (stress1Chunk_sound StressBatch1.ok1 2622 (by decide))⟩,
  ⟨2623, .support (SupportBatch9.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok19 (by rfl) (by rfl))⟩,
  ⟨2624, .support (SupportBatch9.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨2625, .support (SupportBatch9.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨2626, .support (SupportBatch9.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨2627, .support (SupportBatch9.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok20 (by rfl) (by rfl))⟩,
  ⟨2628, .support (SupportBatch9.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨2629, .support (SupportBatch9.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨2630, .positive (stress1Chunk_sound StressBatch1.ok1 2630 (by decide))⟩,
  ⟨2631, .support (SupportBatch9.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨2632, .support (SupportBatch9.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok21 (by rfl) (by rfl))⟩,
  ⟨2633, .support (SupportBatch9.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨2634, .support (SupportBatch9.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨2635, .support (SupportBatch9.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨2636, .support (SupportBatch9.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok22 (by rfl) (by rfl))⟩,
  ⟨2638, .support (SupportBatch9.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨2639, .support (SupportBatch9.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨2640, .support (SupportBatch9.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨2642, .support (SupportBatch9.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok23 (by rfl) (by rfl))⟩,
  ⟨2643, .support (SupportBatch9.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨2645, .support (SupportBatch9.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨2646, .support (SupportBatch9.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨2647, .support (SupportBatch9.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok24 (by rfl) (by rfl))⟩,
  ⟨2648, .positive (stress1Chunk_sound StressBatch1.ok1 2648 (by decide))⟩,
  ⟨2649, .support (SupportBatch9.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨2650, .support (SupportBatch9.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨2651, .support (SupportBatch9.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨2652, .support (SupportBatch9.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch9.ok25 (by rfl) (by rfl))⟩,
  ⟨2653, .support (SupportBatch9.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch9.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block35.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block35.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes35
