module

public import LinePackings.Certificates.Geometry.Coordinates
public import LinePackings.Certificates.Map.GramNearStatement
public import LinePackings.Geometry.SeedNormalization
import LinePackings.Coherence
import LinePackings.Geometry.CompactCongruence
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a near-candidate certificate to a framed subconfiguration

The candidate assignment embeds its labels, including their signs, in the
whole packing. A positive second and third pivot in the nearby reference
precludes vanishing denominators in the certificate's frame coordinates.
An ambient orthogonal transformation realizes all those coordinates at once.
-/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map LinePackings.Certificates.CandidateCoordinates

private theorem positive_seed {g : ℕ → ℕ → ℝ}
    (h1 : 0 < crd g 1 1) (h2 : 0 < crd g 2 2) :
    0 < 1 - g 0 1 ^ 2 ∧
      0 < 1 + 2 * g 0 1 * g 0 2 * g 1 2 - g 0 1 ^ 2 - g 0 2 ^ 2 - g 1 2 ^ 2 := by
  have hk : frK g ≠ 0 := by
    intro hz
    simp only [crd, Nat.one_ne_zero, ite_false, ite_true, hz, div_zero, lt_self_iff_false] at h1
  have ht : frT g ≠ 0 := by
    intro hz
    norm_num [crd, hz] at h2
  have hk0 : 0 < 1 - g 0 1 ^ 2 :=
    Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) hk.symm)
  have ht0 : 0 < 1 - g 0 2 ^ 2 - frE g ^ 2 :=
    Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) ht.symm)
  have hk2 : frK g ^ 2 = 1 - g 0 1 ^ 2 := Real.sq_sqrt hk0.le
  have he : frE g * frK g = g 1 2 - g 0 1 * g 0 2 := div_mul_cancel₀ _ hk
  refine ⟨hk0, ?_⟩
  calc
    0 < (1 - g 0 2 ^ 2 - frE g ^ 2) * frK g ^ 2 := mul_pos ht0 (hk2 ▸ hk0)
    _ = (1 - g 0 2 ^ 2) * frK g ^ 2 - (frE g * frK g)^2 := by ring
    _ = _ := by rw [he, hk2]; ring

private theorem crd_eq_framed {n : ℕ} (hn : 3 ≤ n)
    (Y : SeededConfiguration (Fin.castLE hn)) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i j : Fin n, g i.val j.val = inner ℝ (Y.val i) (Y.val j))
    (i : Fin n) (k : Fin 3) :
    crd g i.val k.val = seedNormalize Y i k := by
  let s := seedParameters Y
  let e := Fin.castLE hn
  have ha : g 0 1 = s.a := hg (e 0) (e 1)
  have hb : g 0 2 = s.b := hg (e 0) (e 2)
  have hc : g 1 2 = s.c := hg (e 1) (e 2)
  have hq : frK g = s.q := by rw [frK, ha]; rfl
  have hh : frE g = s.h := by rw [frE, hc, ha, hb, hq]; rfl
  have ht : frT g = s.t := by rw [frT, hb, hh]; rfl
  have hv (j : Fin 3) : g i.val j.val = inner ℝ (Y.val (e j)) (Y.val i) :=
    (hg i (e j)).trans (real_inner_comm _ _)
  let v (j : Fin 3) := inner ℝ (Y.val (e j)) (Y.val i)
  have hv0 : g i.val 0 = v 0 := hv 0
  have hv1 : g i.val 1 = v 1 := hv 1
  have hv2 : g i.val 2 = v 2 := hv 2
  have hf : seedNormalize Y i = vector3 (v 0) ((v 1 - s.a * v 0) / s.q)
      ((v 2 - s.b * v 0 - s.h * ((v 1 - s.a * v 0) / s.q)) / s.t) :=
    s.coordinates_eq_formula _
  rw [hf]
  fin_cases k
  · exact hv0
  · change (g i.val 1 - g 0 1 * g i.val 0) / frK g = _
    rw [hv1, ha, hv0, hq]
    rfl
  · change (g i.val 2 - g 0 2 * g i.val 0 - frE g * ((g i.val 1 - g 0 1 * g i.val 0) /
      frK g)) / frT g = _
    rw [hv2, hb, hv0, hh, hv1, ha, hq, ht]
    rfl

private theorem aS_unit (assignment : List (ℕ × Bool)) (i : ℕ) :
    aS assignment i = 1 ∨ aS assignment i = -1 := by
  unfold aS
  split <;> simp

/-- In a sufficiently close frame, the signed subconfiguration is genuinely
congruent to its certified coordinates. Its other lines can be retained in
`Z` for a later extension or family-classification argument. -/
theorem exists_framed_of_nearCandN {m n N : ℕ} (hthree : 3 ≤ n) (hm : m ≤ N) (hn : n ≤ N)
    {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1) {R : Configuration 3 n} {ε : ℝ}
    (hp1 : ε < R (Fin.castLE hthree 1) 1) (hp2 : ε < R (Fin.castLE hthree 2) 2)
    {a : List (ℕ × Bool)} (hnear : NearCandN m n (frameCoords R) ε (mapCoordinates X) a) :
    ∃ Z : Configuration 3 N, Congruent X Z ∧ ∃ Q : Configuration 3 n,
      Congruent (Z ∘ Fin.castLE hn) Q ∧ (∀ i, ‖Q i‖ = 1) ∧ coherence Q ≤ coherence X ∧
      Q (Fin.castLE hthree 0) 1 = 0 ∧ Q (Fin.castLE hthree 0) 2 = 0 ∧
      Q (Fin.castLE hthree 1) 2 = 0 ∧ ∀ i k, |Q i k - R i k| ≤ ε := by
  let f (i : Fin n) : Fin N := ⟨aV a i.val, (hnear.1 i.val i.isLt).trans_le hm⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' : aV a i.val = aV a j.val := congrArg Fin.val he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((hnear.2.1 j i h j.isLt) he'.symm).elim
    · exact Fin.ext h
    · exact ((hnear.2.1 i j h i.isLt) he').elim
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hn) f
    (fun _ _ h => Fin.ext (congrArg (@Fin.val N) h)) hf
  let Z : Configuration 3 N := fun j => aS a j.val • X (σ j)
  let Y := Z ∘ Fin.castLE hn
  have hz : Congruent X Z := (congruent_reindex X σ).trans
    (congruent_signs _ _ (fun i => aS_unit a i.val))
  have hzu := hz.unit_norm hunit
  let g := aGram (mapCoordinates X) a
  have hg (i j : Fin n) : g i.val j.val = inner ℝ (Y i) (Y j) := by
    change aS a i.val * aS a j.val * dot3 (mapCoordinates X (f i).val)
      (mapCoordinates X (f j).val) = inner ℝ (aS a i.val • X (σ (Fin.castLE hn i)))
        (aS a j.val • X (σ (Fin.castLE hn j)))
    rw [hσ, hσ, dot3_mapCoordinates, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  let e := Fin.castLE hthree
  have hclose (i : Fin n) (k : Fin 3) : |crd g i.val k.val - R i k| ≤ ε := by
    simpa only [frameCoords_fin] using hnear.2.2 i.val i.isLt k.val k.isLt
  have pivot (j : Fin 3) (hj : ε < R (e j) j) : 0 < crd g j.val j.val := by
    have h := (abs_le.mp (hclose (e j) j)).1
    change -ε ≤ crd g j.val j.val - R (e j) j at h
    linarith only [hj, h]
  have hs := positive_seed (pivot 1 hp1) (pivot 2 hp2)
  have h01 : g 0 1 = inner ℝ (Y (e 0)) (Y (e 1)) := hg (e 0) (e 1)
  have h02 : g 0 2 = inner ℝ (Y (e 0)) (Y (e 2)) := hg (e 0) (e 2)
  have h12 : g 1 2 = inner ℝ (Y (e 1)) (Y (e 2)) := hg (e 1) (e 2)
  rw [h01, h02, h12] at hs
  let T : SeededConfiguration e := ⟨Y, fun j => hzu _, hs⟩
  have hy : coherence Y ≤ coherence X := by
    rw [hz.coherence_eq]
    apply (coherence_le_iff Y (coherence_nonneg _)).mpr
    intro i j hij
    exact abs_inner_le_coherence Z (i := Fin.castLE hn i) (j := Fin.castLE hn j)
      (fun he => hij (Fin.ext (congrArg (@Fin.val N) he)))
  obtain ⟨z0, z1, z2⟩ := seedNormalize_gauge T
  refine ⟨Z, hz, seedNormalize T, congruent_seedNormalize T,
    (congruent_seedNormalize T).unit_norm (fun i => hzu _),
    (coherence_seedNormalize T).le.trans hy, z0, z1, z2, ?_⟩
  intro i k
  rw [← crd_eq_framed hthree T hg]
  exact hclose i k

end LinePackings.Certificates
