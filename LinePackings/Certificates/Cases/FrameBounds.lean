module

public import LinePackings.Certificates.Map.NearEnclosure
public import LinePackings.Certificates.Geometry.Coordinates
public import LinePackings.Arithmetic.RationalBounds

/-! # Candidate boxes in the coordinates of the actual reference packing -/

public section
namespace LinePackings.Certificates.Map
open LinePackings

/-- Use the checked pointwise bounds of a reference frame as the enclosure
read by the map certificate. The two finite comparisons are rational. -/
theorem nearEnc_of_frame_bounds {nd : NearData} {N : ℕ} (hn : nd.n = N)
    (X : Configuration 3 N) (I : Fin N → Fin 3 → ℚ × ℚ)
    (hm : ∀ i k, RationalBounds.Mem (I i k) (X i k))
    (h : ∀ (i : Fin N) (k : Fin 3),
      (ndLo nd i.val k.val : ℚ) ≤ (nd.S1 : ℚ) * ((I i k).1 + 2) ∧
      (nd.S1 : ℚ) * ((I i k).2 + 2) ≤ (ndHi nd i.val k.val : ℚ)) :
    NearEnc nd (frameCoords X) := by
  intro i hi k hk
  let j : Fin N := ⟨i, hn ▸ hi⟩
  let l : Fin 3 := ⟨k, hk⟩
  rw [frameCoords_fin X j l]
  obtain ⟨hlo, hhi⟩ := h j l
  have hl := (Rat.cast_le (K := ℝ)).mpr hlo
  have hu := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hl hu
  obtain ⟨hxl, hxu⟩ := hm j l
  have hs : (0 : ℝ) ≤ nd.S1 := Nat.cast_nonneg _
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left (add_le_add hxl le_rfl) hs),
    (mul_le_mul_of_nonneg_left (add_le_add hxu le_rfl) hs).trans hu⟩

end LinePackings.Certificates.Map
