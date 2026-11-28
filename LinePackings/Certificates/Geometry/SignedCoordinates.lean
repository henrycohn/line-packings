module

public import LinePackings.Certificates.Geometry.Coordinates
public import LinePackings.Certificates.Map.GramStatement
public import LinePackings.Geometry.Contact.LiftedContacts

/-! # Cartesian Gram entries and their signed lifts -/

@[expose] public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

def mapGram {N : ℕ} (X : Configuration 3 N) (i j : ℕ) : ℝ :=
  dot3 (mapCoordinates X i) (mapCoordinates X j)

/-- The lift of a numbered representative on the sheet of the given parity. -/
noncomputable def signedMapPoint {N : ℕ} (X : Configuration 3 N) (i s : ℕ) : Space 3 :=
  sgnR s • WithLp.toLp 2 (mapCoordinates X i)

theorem signedMapPoint_fin {N : ℕ} (X : Configuration 3 N) (i : Fin N) (s : ℕ) :
    signedMapPoint X i.val s = liftedPoint X (i, decide (s % 2 = 1)) := by
  rw [signedMapPoint, mapCoordinates_fin, WithLp.toLp_ofLp]
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;> simp [hs, sgnR, liftedPoint]

theorem inner_signedMapPoint {N : ℕ} (X : Configuration 3 N) (i j a b : ℕ) :
    inner ℝ (signedMapPoint X i a) (signedMapPoint X j b) =
      sgnR (a+b) * mapGram X i j := by
  unfold signedMapPoint mapGram
  rw [real_inner_smul_left, real_inner_smul_right, sgnR_add, mul_assoc]
  rw [← dot3_eq_inner]

theorem gg_mapGram {N : ℕ} {X : Configuration 3 N} (hu : ∀ i, ‖X i‖ = 1)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    gg (mapGram X) i j = mapGram X i j := by
  let p : Fin N := ⟨i, hi⟩
  let q : Fin N := ⟨j, hj⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact gg_lt _ h
  · exact (gg_self _ i).trans (mapCoordinates_unit hu i p.isLt).symm
  · rw [gg_comm, gg_lt _ h, mapGram, mapGram, dot3_mapCoordinates _ q p,
      dot3_mapCoordinates _ p q, real_inner_comm]

end LinePackings.Certificates
