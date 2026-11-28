module

public import LinePackings.Geometry.SignedLabelConfigurations
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Shortest antipodal walk bounds survive the full signed relabelling -/

public section

namespace LinePackings

theorem minimum_antipodal_walk_length_transport {N : ℕ}
    {G H : SimpleGraph (LiftedVertex N)} (I : G ≃g H)
    (hAntipode : ∀ v, I (liftedAntipode v) = liftedAntipode (I v)) (minimum : ℕ)
    (hMinimum : ∀ v : LiftedVertex N, ∀ p : G.Walk v (liftedAntipode v), minimum ≤ p.length) :
    ∀ w : LiftedVertex N, ∀ q : H.Walk w (liftedAntipode w), minimum ≤ q.length := by
  have hInverse (w : LiftedVertex N) : I.symm (liftedAntipode w) = liftedAntipode (I.symm w) := by
    apply I.injective
    rw [I.apply_symm_apply,hAntipode,I.apply_symm_apply]
  intro w q
  have h := hMinimum (I.symm w) ((q.map I.symm.toHom).copy rfl (hInverse w))
  simpa only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_map] using h

end LinePackings
