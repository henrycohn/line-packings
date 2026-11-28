module

public import LinePackings.Basic
public import LinePackings.Certificates.Map.Coordinates

/-! # The Cartesian coordinates used by the signed-map certificates -/

@[expose] public section
namespace LinePackings.Certificates

/-- The certificate language addresses vectors by natural numbers. Its geometric
statements read the first `N` entries of this zero-padded coordinate table. -/
def mapCoordinates {N : ℕ} (X : Configuration 3 N) (i : ℕ) : Fin 3 → ℝ :=
  if hi : i < N then (X ⟨i, hi⟩).ofLp else 0

theorem mapCoordinates_fin {N : ℕ} (X : Configuration 3 N) (i : Fin N) :
    mapCoordinates X i.val = (X i).ofLp := dite_eq_left i.isLt

theorem dot3_eq_inner (a b : Space 3) :
    LinePackings.Certificates.Map.dot3 a.ofLp b.ofLp = inner ℝ a b := by
  simp only [LinePackings.Certificates.Map.dot3, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]

theorem dot3_mapCoordinates {N : ℕ} (X : Configuration 3 N) (i j : Fin N) :
    LinePackings.Certificates.Map.dot3 (mapCoordinates X i.val) (mapCoordinates X j.val) = inner ℝ (X i) (X j) := by
  rw [mapCoordinates_fin, mapCoordinates_fin, dot3_eq_inner]

theorem mapCoordinates_unit {N : ℕ} {X : Configuration 3 N} (hX : ∀ i, ‖X i‖ = 1)
    (i : ℕ) (hi : i < N) :
    LinePackings.Certificates.Map.dot3 (mapCoordinates X i) (mapCoordinates X i) = 1 := by
  rw [dot3_mapCoordinates X ⟨i, hi⟩ ⟨i, hi⟩, real_inner_self_eq_norm_sq, hX, one_pow]

end LinePackings.Certificates

namespace LinePackings.Certificates.Map
open LinePackings LinePackings.Certificates

/-- The same table with natural-number addresses for rows and coordinates. -/
def frameCoords {N : ℕ} (X : Configuration 3 N) (i k : ℕ) : ℝ :=
  if hk : k < 3 then mapCoordinates X i ⟨k, hk⟩ else 0

theorem frameCoords_fin {N : ℕ} (X : Configuration 3 N) (i : Fin N) (k : Fin 3) :
    frameCoords X i.val k.val = X i k := by
  simp only [frameCoords, dite_eq_left k.isLt, mapCoordinates_fin]

end LinePackings.Certificates.Map
