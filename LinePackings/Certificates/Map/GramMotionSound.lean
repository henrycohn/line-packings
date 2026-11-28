module

public import LinePackings.Certificates.Map.GramMotionKernel
public import LinePackings.Certificates.Map.GramMotionStatement
public import LinePackings.Certificates.Map.GramRoomSound

/-!
# Trees whose leaves may end with an improving motion: the soundness

`gramMB_sound`: if the test of `LinePackings.Certificates.Map.GramMotionKernel` accepts a hint for a map, then the statement
`GramMotion` holds: every configuration of the map has a motion that decreases every contact at the first
order.

* `mVec`: the vectors `u_i = ∑_k a_ik x_k` of the data; `mot_sum` writes the number of the statement for a
  dart as a sum over the vertices.
* `cLow_bound`, `cUp_bound`: the bounds of `c g` by an end of the range of `g` and the end of the range of `c`
  that its sign selects; `mt_bound`: the bound of a term.
* `motGo_sound`: the two sums of the test bound the sum of the terms.
* `motionB_sound`: a state that satisfies the invariant and passes `motionB` has the motion `mVec`.
-/

public section

namespace LinePackings.Certificates.Map

/-- The sum of `f k` over `k < n`. -/
noncomputable def vsum (f : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | k + 1 => vsum f k + f k

/-- The coefficient `(i, k)` of the data. -/
noncomputable def mCoef (X i k : Nat) : ℝ := sg (mPos X i k) * (mMag X i k : ℝ)

/-- The vector of the vertex `i` in the motion of the data: the combination of the vectors `x_k`, `k < n`,
with the coefficients. -/
noncomputable def mVec (n X : Nat) (x : Nat → Fin 3 → ℝ) (i : Nat) : Fin 3 → ℝ :=
  fun κ => vsum (fun k => mCoef X i k * x k κ) n

/-- The number of the statement for the vertices `i`, `j` and the sign `σ`, as a sum over the vertices. -/
theorem mot_sum (X : Nat) (x : Nat → Fin 3 → ℝ) (i j : Nat) (σ c : ℝ) (n : Nat) :
    dot3 (fun κ => σ * x j κ - c * x i κ) (mVec n X x i) + dot3 (fun κ => σ * x i κ - c * x j κ) (mVec n X x j)
      = vsum (fun k => mCoef X i k * (σ * dot3 (x j) (x k) - c * dot3 (x i) (x k))
          + mCoef X j k * (σ * dot3 (x i) (x k) - c * dot3 (x j) (x k))) n := by
  induction n with
  | zero => simp [mVec, vsum, dot3]
  | succ n ih =>
    simp only [mVec, vsum, dot3] at ih ⊢
    linear_combination ih

/-! ## The bounds of the terms -/

theorem cLow_bound {clo chi R : Nat} {C g : ℝ} (hC0 : 0 ≤ C) (h1 : (clo : ℝ) ≤ C) (h2 : C ≤ chi)
    (hR : Enc R g) : (cLow clo chi R : ℝ) * ((rLo R : ℝ) - 2 * DR) ≤ C * (DR * g) := by
  have hg : (rLo R : ℝ) - 2 * DR ≤ DR * g := by linarith [hR.1]
  unfold cLow
  cases hb : Nat.ble B1 (rLo R) with
  | true =>
    have hl : (0 : ℝ) ≤ (rLo R : ℝ) - 2 * DR := by
      have : ((B1 : Nat) : ℝ) ≤ (rLo R : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hb
      rw [B1_cast] at this
      linarith
    show (clo : ℝ) * ((rLo R : ℝ) - 2 * DR) ≤ C * (DR * g)
    exact le_trans (mul_le_mul_of_nonneg_right h1 hl) (mul_le_mul_of_nonneg_left hg hC0)
  | false =>
    have hl : (rLo R : ℝ) - 2 * DR ≤ 0 := by
      have hn : ¬ B1 ≤ rLo R := fun h => by
        rw [Nat.ble_eq_true_of_le h] at hb
        cases hb
      have : (rLo R : ℝ) ≤ ((B1 : Nat) : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_le hn)
      rw [B1_cast] at this
      linarith
    show (chi : ℝ) * ((rLo R : ℝ) - 2 * DR) ≤ C * (DR * g)
    exact le_trans (mul_le_mul_of_nonpos_right h2 hl) (mul_le_mul_of_nonneg_left hg hC0)

theorem cUp_bound {clo chi R : Nat} {C g : ℝ} (hC0 : 0 ≤ C) (h1 : (clo : ℝ) ≤ C) (h2 : C ≤ chi)
    (hR : Enc R g) : C * (DR * g) ≤ (cUp clo chi R : ℝ) * ((rHi R : ℝ) - 2 * DR) := by
  have hg : DR * g ≤ (rHi R : ℝ) - 2 * DR := by linarith [hR.2]
  unfold cUp
  cases hb : Nat.ble B1 (rHi R) with
  | true =>
    have hl : (0 : ℝ) ≤ (rHi R : ℝ) - 2 * DR := by
      have : ((B1 : Nat) : ℝ) ≤ (rHi R : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hb
      rw [B1_cast] at this
      linarith
    show C * (DR * g) ≤ (chi : ℝ) * ((rHi R : ℝ) - 2 * DR)
    exact le_trans (mul_le_mul_of_nonneg_left hg hC0) (mul_le_mul_of_nonneg_right h2 hl)
  | false =>
    have hl : (rHi R : ℝ) - 2 * DR ≤ 0 := by
      have hn : ¬ B1 ≤ rHi R := fun h => by
        rw [Nat.ble_eq_true_of_le h] at hb
        cases hb
      have : (rHi R : ℝ) ≤ ((B1 : Nat) : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_le hn)
      rw [B1_cast] at this
      linarith
    show C * (DR * g) ≤ (clo : ℝ) * ((rHi R : ℝ) - 2 * DR)
    exact le_trans (mul_le_mul_of_nonneg_left hg hC0) (mul_le_mul_of_nonpos_right h1 hl)

/-- The two parts of the test bound a term from above. -/
theorem mt_bound {pos s : Bool} {m RA RB clo chi : Nat} {c gA gB : ℝ} (hc0 : 0 ≤ c)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hA : Enc RA gA) (hA1 : gA ≤ 1) (hB : Enc RB gB) :
    DR ^ 2 * (sg pos * (m : ℝ) * (sg s * gA - c * gB))
      ≤ (mtP pos m s RA RB clo chi : ℝ) - (mtN pos m s RA RB clo chi : ℝ) := by
  have hD := DR_pos
  have hC0 : 0 ≤ DR * c := mul_nonneg hD.le hc0
  obtain ⟨sl, sh⟩ := signed_enc hA hA1 s
  have lo := cLow_bound hC0 h1 h2 hB
  have up := cUp_bound hC0 h1 h2 hB
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases pos with
  | true =>
    show _ ≤ ((m * (shi s RA * DN + cLow clo chi RB * B1) : Nat) : ℝ)
      - ((m * (B1 * DN + cLow clo chi RB * rLo RB) : Nat) : ℝ)
    push_cast
    rw [DN_cast, B1_cast, sg_true]
    have t := mul_le_mul_of_nonneg_left (by linarith [sh] : DR * (sg s * gA) ≤ (shi s RA : ℝ) - 2 * DR) hD.le
    have key : DR * (DR * (sg s * gA)) - DR * c * (DR * gB)
        ≤ ((shi s RA : ℝ) - 2 * DR) * DR - (cLow clo chi RB : ℝ) * ((rLo RB : ℝ) - 2 * DR) := by linarith
    have := mul_le_mul_of_nonneg_left key hm
    linarith
  | false =>
    show _ ≤ ((m * (B1 * DN + cUp clo chi RB * rHi RB) : Nat) : ℝ)
      - ((m * (slo s RA * DN + cUp clo chi RB * B1) : Nat) : ℝ)
    push_cast
    rw [DN_cast, B1_cast, sg_false]
    have t := mul_le_mul_of_nonneg_left (by linarith [sl] : (slo s RA : ℝ) - 2 * DR ≤ DR * (sg s * gA)) hD.le
    have key : DR * c * (DR * gB) - DR * (DR * (sg s * gA))
        ≤ (cUp clo chi RB : ℝ) * ((rHi RB : ℝ) - 2 * DR) - ((slo s RA : ℝ) - 2 * DR) * DR := by linarith
    have := mul_le_mul_of_nonneg_left key hm
    linarith

/-! ## A dart -/

section Dart

variable {clo chi St X n : Nat} {c : ℝ} {g : Nat → Nat → ℝ}

/-- The two sums of the test bound the sum of the terms of a dart. -/
theorem motGo_sound {i j : Nat} {s : Bool} (hc0 : 0 ≤ c) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi)
    (hE : ∀ p q, p < n → q < n → Enc (slot St p q) (g p q)) (hg1 : ∀ p q, p < n → q < n → g p q ≤ 1)
    (hi : i < n) (hj : j < n) :
    ∀ k, k ≤ n → ∀ P N : Nat, motGo clo chi St X i j s k P N = true →
      DR ^ 2 * vsum (fun k => mCoef X i k * (sg s * g j k - c * g i k)
        + mCoef X j k * (sg s * g i k - c * g j k)) k + (P : ℝ) < (N : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _ P N h
    have hn : P + 1 ≤ N := Nat.le_of_ble_eq_true h
    have c' : ((P + 1 : Nat) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    push_cast at c'
    simp only [vsum]
    linarith
  | succ k ih =>
    intro hk P N h
    have h' : motGo clo chi St X i j s k
        (P + mtP (mPos X i k) (mMag X i k) s (slot St j k) (slot St i k) clo chi
          + mtP (mPos X j k) (mMag X j k) s (slot St i k) (slot St j k) clo chi)
        (N + mtN (mPos X i k) (mMag X i k) s (slot St j k) (slot St i k) clo chi
          + mtN (mPos X j k) (mMag X j k) s (slot St i k) (slot St j k) clo chi) = true := h
    have r := ih (by omega) _ _ h'
    push_cast at r
    have hk' : k < n := by omega
    have b1 := mt_bound (pos := mPos X i k) (s := s) (m := mMag X i k) hc0 h1 h2 (hE j k hj hk')
      (hg1 j k hj hk') (hE i k hi hk')
    have b2 := mt_bound (pos := mPos X j k) (s := s) (m := mMag X j k) hc0 h1 h2 (hE i k hi hk')
      (hg1 i k hi hk') (hE j k hj hk')
    have e1 : mCoef X i k = sg (mPos X i k) * (mMag X i k : ℝ) := rfl
    have e2 : mCoef X j k = sg (mPos X j k) * (mMag X j k : ℝ) := rfl
    simp only [vsum]
    rw [e1, e2]
    linarith

end Dart

/-! ## A state -/

section State

variable {P : GPar} {t : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ}

/-- A state that satisfies the invariant and passes the test: the configuration has the motion of the data. -/
theorem motionB_sound {clo chi St X : Nat} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1)
    (hS : GramSat P t c (gmat x)) (hI : SInv t (gmat x) St) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t)
    (h : motionB t clo chi St X = true) : HasMotion t c x := by
  have hD := DR_pos
  have hE : ∀ p q, p < nv t → q < nv t → Enc (slot St p q) ((fun i j => dot3 (x i) (x j)) p q) := by
    intro p q hp hq
    have := hI p q hp hq
    rwa [gg_gmat hx hp] at this
  have hg1 : ∀ p q, p < nv t → q < nv t → (fun i j => dot3 (x i) (x j)) p q ≤ 1 := by
    intro p q hp hq
    have := (gg_one hS hc1 hp hq).2
    rwa [gg_gmat hx hp] at this
  refine ⟨mVec (nv t) X x, fun a ha => ?_⟩
  obtain ⟨hi, hj⟩ := hwf a ha
  have ha' : a < 24 * nv t := by omega
  have hb := allLt_true h a ha'
  rcases bor_true hb with hb1 | hb2
  · have hd' : dartB t a = true := ha
    rw [hd'] at hb1
    exact Bool.noConfusion hb1
  · have r := motGo_sound (g := fun i j => dot3 (x i) (x j)) hc0 h1 h2 hE hg1 hi hj (nv t) (le_refl _) 0 0 hb2
    simp only [sg_even, Nat.cast_zero, add_zero] at r
    rw [mot_sum]
    have hD2 : 0 < DR ^ 2 := by positivity
    by_contra hn
    have := mul_nonneg hD2.le (not_lt.mp hn)
    linarith

end State

/-- **Soundness of the test with leaves that end with an improving motion.** If the test accepts a hint for
the map `t`, then every configuration of unit vectors of `ℝ³` whose determinants have the signs that the map
prescribes and whose inner products satisfy the system of `t` with the range `P` of the coherence has vectors
`u_i` with `(s x_j - c x_i) · u_i + (s x_i - c x_j) · u_j < 0` for every edge. -/
theorem gramMB_sound {P : GPar} {t h : Nat} (hb : gramMB P t h = true) : GramMotion P t := by
  intro c x hx hR hS
  refine gramOG_sound (Q := HasMotion t c x) (plain := plainM t) ?_ hb hR hS
  intro L mo fs hO hF hnv hwf clo chi St m X hc1 h35 h1 h2 hchi hle hI hp
  have hp' : (Bool.rec (motive := fun _ => Bool)
      (vfold true L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (vfin (motionB t clo chi) L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (Nat.beq (Nat.land X 1) 1)) = true := hp
  cases hk : Nat.beq (Nat.land X 1) 1 with
  | false =>
    rw [hk] at hp'
    exact (vfold_sound hx hO hS hnv hc1 h35 h1 h2 hchi hle hwf hF
      _ _ _ hI hp').elim
  | true =>
    rw [hk] at hp'
    obtain ⟨X', S', hI', hfin⟩ := vfin_sound hx hO hS hnv hc1 h35 h1 h2 hchi hle hwf hF _ _ _ hI hp'
    have hD := DR_pos
    have hc0 : 0 ≤ c := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg hD (not_le.mp hneg)
      linarith [(Nat.cast_nonneg clo : (0 : ℝ) ≤ clo)]
    exact motionB_sound hx hS hI' hc0 hc1 h1 h2 hwf hfin

/-- Every configuration of one of the maps with the indices `is` of a table has an improving motion. -/
theorem gramMChunk_sound {P : GPar} {tab is hs : List Nat} (h : gramMChunk P tab is hs = true) :
    ∀ i ∈ is, GramMotion P (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramMB P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramMB_sound hh

end LinePackings.Certificates.Map
