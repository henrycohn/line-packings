module

public import LinePackings.Certificates.Geometry.GramContacts
import LinePackings.Geometry.SignedQuadrilateralIdentities
import Mathlib.Tactic.FinCases

/-! # Positive four-cycles in the packed map -/

public section
namespace LinePackings.Certificates.PackedContacts
open LinePackings.Certificates.Map

private theorem encoded_tail (i j a : ℕ) (hj : j < 12) :
    (24*i+2*j+a%2)/24 = i := by omega

private theorem encoded_head (i j a : ℕ) (hj : j < 12) :
    hd (24*i+2*j+a%2) = j := by
  change (24*i+2*j+a%2) % 24 / 2 = j
  omega

/-- The two Gram equations for a positive quadrilateral, in the original
representative signs. Only its four signed darts are needed. -/
theorem positive_quadrilateral {N t : ℕ} {X : Configuration 3 N} (H : PackedContacts X t)
    {a b v f : ℕ} (h : PosQuad t a b v f) :
    let g := gg (mapGram X)
    let D := 1 + sgnR (a+b) * g (hd a) (hd b)
    D * (1 + sgnR f * g (a/24) v) = 4*(coherence X)^2 ∧
    ∀ k, k < nv t →
      D * (g (a/24) k + sgnR f * g v k) =
        2*coherence X*(sgnR a*g (hd a) k + sgnR b*g (hd b) k) := by
  obtain ⟨ha, hb, hba, hab, hav, hfa, hfb⟩ := h
  have h₀ := (H.ends _ ha).2
  have h₁ := (H.ends _ ha).1
  have h₂ := (H.ends _ hb).2
  have h12 (d : ℕ) : hd d < 12 := by change d % 24 / 2 < 12; omega
  have h₃ : v < nv t := by
    simpa only [encoded_tail v (hd a) (a%2+f) (h12 a)] using (H.ends _ hfa).1
  let Y : Configuration 3 4 := ![signedMapPoint X (hd a) a, signedMapPoint X (a/24) 0,
    signedMapPoint X (hd b) b, signedMapPoint X v f]
  have hu : ∀ i, ‖Y i‖ = 1 := by
    intro i
    fin_cases i
    · exact H.signed_norm _ h₀ _
    · exact H.signed_norm _ h₁ _
    · exact H.signed_norm _ h₂ _
    · exact H.signed_norm _ h₃ _
  have e01 : inner ℝ (Y 0) (Y 1) = coherence X :=
    (real_inner_comm _ _).trans (H.signed_contact ha rfl rfl (by omega))
  have e12 : inner ℝ (Y 1) (Y 2) = coherence X :=
    H.signed_contact hb hba rfl (by omega)
  have e23 : inner ℝ (Y 2) (Y 3) = coherence X := (real_inner_comm _ _).trans
    (H.signed_contact hfb (encoded_tail _ _ _ (h12 b)) (encoded_head _ _ _ (h12 b)) (by omega))
  have e30 : inner ℝ (Y 3) (Y 0) = coherence X :=
    H.signed_contact hfa (encoded_tail _ _ _ (h12 a)) (encoded_head _ _ _ (h12 a)) (by omega)
  have n02 : Y 0 ≠ Y 2 := H.signed_ne h₀ h₂ hab _ _
  have n13 : Y 1 ≠ Y 3 := H.signed_ne h₁ h₃ hav _ _
  have eqn := equilateral_quadrilateral_diagonal_identity Y hu e01 e12 e23 e30 n02 n13
  have reflection := equilateral_quadrilateral_reflection_inner Y hu e01 e12 e23 e30 n02 n13
  have y0 : Y 0 = signedMapPoint X (hd a) a := rfl
  have y1 : Y 1 = signedMapPoint X (a/24) 0 := rfl
  have y2 : Y 2 = signedMapPoint X (hd b) b := rfl
  have y3 : Y 3 = signedMapPoint X v f := rfl
  dsimp only
  rw [H.gg_eq h₀ h₂, H.gg_eq h₁ h₃]
  constructor
  · simpa only [y0, y1, y2, y3, inner_signedMapPoint, Nat.zero_add] using eqn
  · intro k hk
    rw [H.gg_eq h₁ hk, H.gg_eq h₃ hk, H.gg_eq h₀ hk, H.gg_eq h₂ hk]
    simpa only [y0, y1, y2, y3, inner_signedMapPoint, Nat.add_zero,
      show sgnR 0 = 1 from rfl, one_mul] using reflection (signedMapPoint X k 0)

end LinePackings.Certificates.PackedContacts
