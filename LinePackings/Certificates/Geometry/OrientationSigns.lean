module

public import LinePackings.Certificates.Geometry.SignedCoordinates
public import LinePackings.Certificates.Geometry.StressOrientation

/-! # Transferring determinant signs from lifted neighbors to representatives -/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

theorem signed_triple_eq {N : ℕ} (X : Configuration 3 N) (i j k a b c : ℕ) :
    tripleDet (signedMapPoint X i a) (signedMapPoint X j b) (signedMapPoint X k c) =
      sgnR (a+b+c) * det3 (mapCoordinates X i) (mapCoordinates X j) (mapCoordinates X k) := by
  have mid (r : ℝ) (x y z : Space 3) : tripleDet x (r • y) z = r * tripleDet x y z := by
    rw [tripleDet_cyclic, tripleDet_smul_left, ← tripleDet_cyclic x y z]
  unfold signedMapPoint
  rw [tripleDet_smul_left, mid, tripleDet_smul_right, ← det3_eq_tripleDet]
  simp only [sgnR_add, mul_assoc]

theorem signIs_of_signed_triple_pos {N : ℕ} {X : Configuration 3 N} {i j k a b c : ℕ}
    (h : 0 < tripleDet (signedMapPoint X i a) (signedMapPoint X j b) (signedMapPoint X k c)) :
    SignIs ((a+b+c)%2) (det3 (mapCoordinates X i) (mapCoordinates X j) (mapCoordinates X k)) := by
  rw [signed_triple_eq, sgnR] at h
  rcases Nat.mod_two_eq_zero_or_one (a+b+c) with hs | hs
  · exact Or.inl ⟨hs, by simpa only [hs, ite_true, one_mul] using h⟩
  · exact Or.inr ⟨hs, by simpa only [hs, Nat.one_ne_zero, ite_false, neg_one_mul, neg_pos] using h⟩

theorem signIs_of_signed_triple_neg {N : ℕ} {X : Configuration 3 N} {i j k a b c : ℕ}
    (h : tripleDet (signedMapPoint X i a) (signedMapPoint X j b) (signedMapPoint X k c) < 0) :
    SignIs ((a+b+c+1)%2) (det3 (mapCoordinates X i) (mapCoordinates X j) (mapCoordinates X k)) := by
  rw [signed_triple_eq, sgnR] at h
  rcases Nat.mod_two_eq_zero_or_one (a+b+c) with hs | hs
  · exact Or.inr ⟨by omega, by simpa only [hs, ite_true, one_mul] using h⟩
  · exact Or.inl ⟨by omega, by simpa only [hs, Nat.one_ne_zero, ite_false, neg_one_mul, neg_lt_zero] using h⟩

end LinePackings.Certificates
