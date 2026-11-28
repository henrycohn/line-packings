module

public import LinePackings.Certificates.Map.GramSound
public import LinePackings.Certificates.Map.GramVecStatement
public import LinePackings.Certificates.Map.Frame
public import Mathlib.Analysis.Real.Sqrt

/-!
# Trees for inner products of vectors of `ℝ³`: soundness

`gramVB_sound`: if the test accepts a hint for a map, then no unit vectors of `ℝ³` have inner products that
satisfy the system of the map (`GramVecInfeasible`). `gramOB_sound`: if the test with orientations accepts a
hint, then no such vectors have, in addition, determinants with the signs that the map prescribes
(`GramOrientInfeasible`).

The proof extends that of `LinePackings.Certificates.Map.GramSound`. The invariant of a derivation is the same: every slot of
the state encloses the inner product of its pair. An entry of the old kinds preserves it by `gstep_ok`, applied
to the matrix of the inner products. For an entry with coordinates (`coordStep_ok`) the accepted claims enclose
the numbers `κ`, `η`, `θ` of the frame (`frameB_sound`) and the coordinates of the vertices (`vertB_sound`); the
relations between them are those of `frame_coords` (`LinePackings.Certificates.Map.Frame`). The bound `|η| ≤ 1` is the Gram
determinant of the three vectors of the frame, and the bounds of the coordinates are the norm of a unit vector.

For three neighbours of a vertex (`nbStep_ok`) the claims enclose the numbers of the relation `neighbor_rel`
(`nbB_sound`); the sign of the product of the two determinants comes from the derivation of orientations
(`sign_prod`), whose entries are signs that follow from the constraints of the map. For a negative
quadrilateral (`nqStep_ok`) the relation is `negquad_rel`.

The products of the test are natural numbers with an offset: `pcN x y` stands for the product of two end
points plus `60 · 2^96`. The lemmas `pminN_le`, `le_pmaxN`, `le_sqmaxN` and `msqN_le` translate them.
-/

public section

namespace LinePackings.Certificates.Map

/-! ## The offsets -/

theorem BIG_cast : ((BIG : Nat) : ℝ) = 60 * DR ^ 2 := by unfold BIG DR; norm_num

theorem DD_cast : ((DD : Nat) : ℝ) = DR ^ 2 := by unfold DD DR; norm_num

theorem KD_cast : ((KD : Nat) : ℝ) = 58 * DR ^ 2 := by unfold KD DR; norm_num

/-- The square of a number of a range is at most the larger square of the two end points. -/
theorem le_sqmaxN {R : Nat} (hR : R < 2 ^ 104) {X : ℝ} (hX : Enc R X) :
    (DR * X) ^ 2 ≤ (sqmaxN R : ℝ) - 60 * DR ^ 2 := by
  have c1 := pcN_cast (rLo_lt R) (rLo_lt R)
  have c2 := pcN_cast (rHi_lt hR) (rHi_lt hR)
  have m1 : (pcN (rLo R) (rLo R) : ℝ) ≤ sqmaxN R := by exact_mod_cast le_maxN_left _ _
  have m2 : (pcN (rHi R) (rHi R) : ℝ) ≤ sqmaxN R := by exact_mod_cast le_maxN_right _ _
  obtain ⟨h1, h2⟩ := hX
  rcases le_total 0 (DR * X) with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (rHi R : ℝ) - 2 * DR - DR * X)
      (by linarith : (0 : ℝ) ≤ (rHi R : ℝ) - 2 * DR + DR * X)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ DR * X - ((rLo R : ℝ) - 2 * DR))
      (by linarith : (0 : ℝ) ≤ -(DR * X) - ((rLo R : ℝ) - 2 * DR))]

/-- The least square on a range is at most the square of a number of the range. -/
theorem msqN_enc {R : Nat} {X : ℝ} (hX : Enc R X) : (msqN R : ℝ) ≤ (DR * X) ^ 2 :=
  msqN_le (R := R) (X := DR * X) hX.1 hX.2

/-! ## Claims for quotients and roots -/

/-- The lower end of a claim that `lowB` accepts is a lower bound. -/
theorem lowB_sound {l klo khi lhs rhs : Nat} (h : lowB l klo khi lhs rhs = true) (hl : l < 2 ^ 52)
    (hk1 : klo < 2 ^ 52) (hk2 : khi < 2 ^ 52) {T K : ℝ} (hT : -DR ≤ T) (hK1 : (klo : ℝ) - 2 * DR ≤ K)
    (hK2 : K ≤ (khi : ℝ) - 2 * DR) (hK : 0 < K) (hρ : (rhs : ℝ) - lhs - 60 * DR ^ 2 ≤ T * K) :
    (l : ℝ) ≤ T + 2 * DR := by
  rcases bor_true h with h1 | h2
  · have a1 : l + DN ≤ B1 := Nat.le_of_ble_eq_true h1
    have a2 : ((l + DN : Nat) : ℝ) ≤ ((B1 : Nat) : ℝ) := by exact_mod_cast a1
    push_cast at a2
    rw [DN_cast, B1_cast] at a2
    linarith
  · obtain ⟨a, b⟩ := band_true h2
    have a1 : pcN l klo + lhs ≤ rhs := Nat.le_of_ble_eq_true a
    have b1 : pcN l khi + lhs ≤ rhs := Nat.le_of_ble_eq_true b
    have a2 : ((pcN l klo + lhs : Nat) : ℝ) ≤ (rhs : ℝ) := by exact_mod_cast a1
    have b2 : ((pcN l khi + lhs : Nat) : ℝ) ≤ (rhs : ℝ) := by exact_mod_cast b1
    push_cast at a2 b2
    rw [pcN_cast hl hk1] at a2
    rw [pcN_cast hl hk2] at b2
    have key : ((l : ℝ) - 2 * DR) * K ≤ T * K := by
      rcases le_total 0 ((l : ℝ) - 2 * DR) with s | s
      · nlinarith [mul_nonneg s (sub_nonneg.mpr hK2)]
      · nlinarith [mul_nonneg (neg_nonneg.mpr s) (sub_nonneg.mpr hK1)]
    by_contra hn
    nlinarith [mul_pos (by linarith [not_le.mp hn] : (0 : ℝ) < (l : ℝ) - 2 * DR - T) hK]

/-- The upper end of a claim that `highB` accepts is an upper bound. -/
theorem highB_sound {u klo khi lhs rhs : Nat} (h : highB u klo khi lhs rhs = true) (hu : u < 2 ^ 52)
    (hk1 : klo < 2 ^ 52) (hk2 : khi < 2 ^ 52) {T K : ℝ} (hT : T ≤ DR) (hK1 : (klo : ℝ) - 2 * DR ≤ K)
    (hK2 : K ≤ (khi : ℝ) - 2 * DR) (hK : 0 < K) (hρ : T * K ≤ (lhs : ℝ) - rhs - 60 * DR ^ 2) :
    T + 2 * DR ≤ (u : ℝ) := by
  rcases bor_true h with h1 | h2
  · have a1 : B1 + DN ≤ u := Nat.le_of_ble_eq_true h1
    have a2 : ((B1 + DN : Nat) : ℝ) ≤ (u : ℝ) := by exact_mod_cast a1
    push_cast at a2
    rw [DN_cast, B1_cast] at a2
    linarith
  · obtain ⟨a, b⟩ := band_true h2
    have a1 : lhs ≤ pcN u klo + rhs := Nat.le_of_ble_eq_true a
    have b1 : lhs ≤ pcN u khi + rhs := Nat.le_of_ble_eq_true b
    have a2 : (lhs : ℝ) ≤ ((pcN u klo + rhs : Nat) : ℝ) := by exact_mod_cast a1
    have b2 : (lhs : ℝ) ≤ ((pcN u khi + rhs : Nat) : ℝ) := by exact_mod_cast b1
    push_cast at a2 b2
    rw [pcN_cast hu hk1] at a2
    rw [pcN_cast hu hk2] at b2
    have key : T * K ≤ ((u : ℝ) - 2 * DR) * K := by
      rcases le_total 0 ((u : ℝ) - 2 * DR) with s | s
      · nlinarith [mul_nonneg s (sub_nonneg.mpr hK1)]
      · nlinarith [mul_nonneg (neg_nonneg.mpr s) (sub_nonneg.mpr hK2)]
    by_contra hn
    nlinarith [mul_pos (by linarith [not_le.mp hn] : (0 : ℝ) < T - ((u : ℝ) - 2 * DR)) hK]

/-- The positive root of a number `r`, between the ends of a claim whose squares enclose `r`. -/
theorem root_enc {q : Nat} {r : ℝ} (h1 : B1 + 1 ≤ rLo q) (h2 : B1 ≤ rHi q)
    (hlo : ((rLo q : ℝ) - 2 * DR) ^ 2 ≤ DR ^ 2 * r) (hhi : DR ^ 2 * r ≤ ((rHi q : ℝ) - 2 * DR) ^ 2) :
    ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 = r ∧ Enc q κ := by
  have hD := DR_pos
  have a1 : (1 : ℝ) ≤ (rLo q : ℝ) - 2 * DR := by
    have : ((B1 + 1 : Nat) : ℝ) ≤ (rLo q : ℝ) := by exact_mod_cast h1
    push_cast at this
    rw [B1_cast] at this
    linarith
  have a2 : (0 : ℝ) ≤ (rHi q : ℝ) - 2 * DR := by
    have : ((B1 : Nat) : ℝ) ≤ (rHi q : ℝ) := by exact_mod_cast h2
    rw [B1_cast] at this
    linarith
  have hr : 0 < r := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ DR ^ 2) (not_lt.mp hn)
    nlinarith
  have hs : (DR * Real.sqrt r) ^ 2 = DR ^ 2 * r := by rw [mul_pow, Real.sq_sqrt hr.le]
  have hs0 : 0 ≤ DR * Real.sqrt r := mul_nonneg hD.le (Real.sqrt_nonneg r)
  refine ⟨Real.sqrt r, Real.sqrt_pos.mpr hr, Real.sq_sqrt hr.le, ?_, ?_⟩
  · have : (rLo q : ℝ) - 2 * DR ≤ DR * Real.sqrt r := by
      by_contra hn
      have hn' := not_le.mp hn
      nlinarith [mul_pos (sub_pos.mpr hn') (by linarith : (0 : ℝ) < (rLo q : ℝ) - 2 * DR + DR * Real.sqrt r)]
    linarith
  · have : DR * Real.sqrt r ≤ (rHi q : ℝ) - 2 * DR := by
      by_contra hn
      have hn' := not_le.mp hn
      nlinarith [mul_pos (sub_pos.mpr hn') (by linarith : (0 : ℝ) < DR * Real.sqrt r + ((rHi q : ℝ) - 2 * DR))]
    linarith

/-! ## The frame and the coordinates -/

/-- The claims that `frameB` accepts enclose the numbers `κ`, `η`, `θ` of the frame of three vectors with the
inner products `X`, `Y`, `Z`, whose Gram determinant is nonnegative; both roots are positive. -/
theorem frameB_sound {x y z q h H : Nat} (hb : frameB x y z q h H = true) (hx : x < 2 ^ 104) (hy : y < 2 ^ 104)
    (hq : q < 2 ^ 104) (hh : h < 2 ^ 104) (hH : H < 2 ^ 104) {X Y Z : ℝ} (eX : Enc x X) (eY : Enc y Y)
    (eZ : Enc z Z) (hgram : 0 ≤ 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2) :
    ∃ κ η θ : ℝ, 0 < κ ∧ κ ^ 2 = 1 - X ^ 2 ∧ η * κ = Z - X * Y ∧ 0 < θ ∧ θ ^ 2 = 1 - Y ^ 2 - η ^ 2 ∧
      Enc q κ ∧ Enc h η ∧ Enc H θ := by
  have hD := DR_pos
  have hD2 : 0 < DR ^ 2 := by positivity
  obtain ⟨t1, r1⟩ := band_true hb
  obtain ⟨t2, r2⟩ := band_true r1
  obtain ⟨t3, r3⟩ := band_true r2
  obtain ⟨t4, r4⟩ := band_true r3
  obtain ⟨t5, r5⟩ := band_true r4
  obtain ⟨t6, r6⟩ := band_true r5
  obtain ⟨t7, r7⟩ := band_true r6
  obtain ⟨t8, r8⟩ := band_true r7
  obtain ⟨t9, t10⟩ := band_true r8
  have ql := rLo_lt q
  have qh := rHi_lt hq
  -- the first root
  have n3 : pcN (rLo q) (rLo q) + sqmaxN x ≤ DD + 2 * BIG := Nat.le_of_ble_eq_true t3
  have n4 : DD + BIG ≤ pcN (rHi q) (rHi q) + msqN x := Nat.le_of_ble_eq_true t4
  have c3 : ((pcN (rLo q) (rLo q) + sqmaxN x : Nat) : ℝ) ≤ ((DD + 2 * BIG : Nat) : ℝ) := by exact_mod_cast n3
  have c4 : ((DD + BIG : Nat) : ℝ) ≤ ((pcN (rHi q) (rHi q) + msqN x : Nat) : ℝ) := by exact_mod_cast n4
  push_cast at c3 c4
  rw [pcN_cast ql ql, DD_cast, BIG_cast] at c3
  rw [pcN_cast qh qh, DD_cast, BIG_cast] at c4
  have sx := le_sqmaxN hx eX
  have mx := msqN_enc eX
  obtain ⟨κ, hκ, hκ2, eq⟩ := root_enc (q := q) (r := 1 - X ^ 2) (Nat.le_of_ble_eq_true t1)
    (Nat.le_of_ble_eq_true t2) (by linarith only [c3, sx]) (by linarith only [c4, mx])
  -- the quotient
  have hκ0 : κ ≠ 0 := hκ.ne'
  obtain ⟨η, hηdef⟩ : ∃ η, η = (Z - X * Y) / κ := ⟨_, rfl⟩
  have hη : η * κ = Z - X * Y := by rw [hηdef]; exact div_mul_cancel₀ _ hκ0
  have hκ2pos : 0 < κ ^ 2 := by positivity
  have hη2 : η ^ 2 ≤ 1 - Y ^ 2 := by
    have e : (η * κ) ^ 2 ≤ κ ^ 2 * (1 - Y ^ 2) := by rw [hη, hκ2]; linarith only [hgram]
    have e' : κ ^ 2 * η ^ 2 ≤ κ ^ 2 * (1 - Y ^ 2) := by linarith only [e]
    exact le_of_mul_le_mul_left e' hκ2pos
  have hη1 : -1 ≤ η ∧ η ≤ 1 := by
    constructor <;> nlinarith only [hη2, sq_nonneg Y]
  have k1 : (rLo q : ℝ) - 2 * DR ≤ DR * κ := by linarith only [eq.1]
  have k2 : DR * κ ≤ (rHi q : ℝ) - 2 * DR := by linarith only [eq.2]
  have kpos : 0 < DR * κ := mul_pos hD hκ
  have t5' : lowB (rLo h) (rLo q) (rHi q) (pmaxN x y) (rLo z * DN + KD + BIG) = true := t5
  have t6' : highB (rHi h) (rLo q) (rHi q) (rHi z * DN + KD + BIG) (pminN x y) = true := t6
  have pxy := pminN_le hx hy eX eY
  have Pxy := le_pmaxN hx hy eX eY
  have zlo : (rLo z : ℝ) * DR ≤ (DR * Z + 2 * DR) * DR := mul_le_mul_of_nonneg_right eZ.1 hD.le
  have zhi : (DR * Z + 2 * DR) * DR ≤ (rHi z : ℝ) * DR := mul_le_mul_of_nonneg_right eZ.2 hD.le
  have eη : DR * η * (DR * κ) = DR ^ 2 * (Z - X * Y) := by rw [← hη]; ring
  have Tlo : -DR ≤ DR * η := by linarith only [mul_le_mul_of_nonneg_left hη1.1 hD.le]
  have Thi : DR * η ≤ DR := by linarith only [mul_le_mul_of_nonneg_left hη1.2 hD.le]
  have eh : Enc h η := by
    constructor
    · have ρ : ((rLo z * DN + KD + BIG : Nat) : ℝ) - (pmaxN x y : ℝ) - 60 * DR ^ 2 ≤ DR * η * (DR * κ) := by
        push_cast
        rw [DN_cast, KD_cast, BIG_cast, eη]
        linarith only [zlo, Pxy]
      exact lowB_sound t5' (rLo_lt h) ql qh Tlo k1 k2 kpos ρ
    · have ρ : DR * η * (DR * κ) ≤ ((rHi z * DN + KD + BIG : Nat) : ℝ) - (pminN x y : ℝ) - 60 * DR ^ 2 := by
        push_cast
        rw [DN_cast, KD_cast, BIG_cast, eη]
        linarith only [zhi, pxy]
      exact highB_sound t6' (rHi_lt hh) ql qh Thi k1 k2 kpos ρ
  -- the second root
  have Hl := rLo_lt H
  have Hh := rHi_lt hH
  have n9 : pcN (rLo H) (rLo H) + sqmaxN y + sqmaxN h ≤ DD + 3 * BIG := Nat.le_of_ble_eq_true t9
  have n10 : DD + BIG ≤ pcN (rHi H) (rHi H) + msqN y + msqN h := Nat.le_of_ble_eq_true t10
  have c9 : ((pcN (rLo H) (rLo H) + sqmaxN y + sqmaxN h : Nat) : ℝ) ≤ ((DD + 3 * BIG : Nat) : ℝ) := by
    exact_mod_cast n9
  have c10 : ((DD + BIG : Nat) : ℝ) ≤ ((pcN (rHi H) (rHi H) + msqN y + msqN h : Nat) : ℝ) := by
    exact_mod_cast n10
  push_cast at c9 c10
  rw [pcN_cast Hl Hl, DD_cast, BIG_cast] at c9
  rw [pcN_cast Hh Hh, DD_cast, BIG_cast] at c10
  have sy := le_sqmaxN hy eY
  have my := msqN_enc eY
  have sh := le_sqmaxN hh eh
  have mh := msqN_enc eh
  obtain ⟨θ, hθ, hθ2, eH⟩ := root_enc (q := H) (r := 1 - Y ^ 2 - η ^ 2) (Nat.le_of_ble_eq_true t7)
    (Nat.le_of_ble_eq_true t8) (by linarith only [c9, sy, sh]) (by linarith only [c10, my, mh])
  exact ⟨κ, η, θ, hκ, hκ2, hη, hθ, hθ2, eq, eh, eH⟩

/-- The claims that `vertB` accepts enclose the second and the third coordinate of a vertex. -/
theorem vertB_sound {x y q h H f a b s t : Nat} (hb : vertB x y q h H f a b s t = true) (hx : x < 2 ^ 104)
    (hy : y < 2 ^ 104) (hq : q < 2 ^ 104) (hh : h < 2 ^ 104) (hH : H < 2 ^ 104) (hf : f < 2 ^ 104)
    (hs : s < 2 ^ 104) (ht : t < 2 ^ 104) {X Y κ η θ F A B σ τ : ℝ} (eX : Enc x X) (eY : Enc y Y)
    (eq : Enc q κ) (eh : Enc h η) (eH : Enc H θ) (eF : Enc f F) (eA : Enc a A) (eB : Enc b B) (hκ : 0 < κ)
    (hθ : 0 < θ) (hσ : σ * κ = A - X * F) (hτ : τ * θ = B - Y * F - η * σ) (hσ1 : -1 ≤ σ ∧ σ ≤ 1)
    (hτ1 : -1 ≤ τ ∧ τ ≤ 1) : Enc s σ ∧ Enc t τ := by
  have hD := DR_pos
  obtain ⟨t1, r1⟩ := band_true hb
  obtain ⟨t2, r2⟩ := band_true r1
  obtain ⟨t3, t4⟩ := band_true r2
  have t1' : lowB (rLo s) (rLo q) (rHi q) (pmaxN x f) (rLo a * DN + KD + BIG) = true := t1
  have t2' : highB (rHi s) (rLo q) (rHi q) (rHi a * DN + KD + BIG) (pminN x f) = true := t2
  have t3' : lowB (rLo t) (rLo H) (rHi H) (pmaxN y f + pmaxN h s) (rLo b * DN + KD + 2 * BIG) = true := t3
  have t4' : highB (rHi t) (rLo H) (rHi H) (rHi b * DN + KD + 2 * BIG) (pminN y f + pminN h s) = true := t4
  have ql := rLo_lt q
  have qh := rHi_lt hq
  have Hl := rLo_lt H
  have Hh := rHi_lt hH
  have pxf := pminN_le hx hf eX eF
  have Pxf := le_pmaxN hx hf eX eF
  have k1 : (rLo q : ℝ) - 2 * DR ≤ DR * κ := by linarith only [eq.1]
  have k2 : DR * κ ≤ (rHi q : ℝ) - 2 * DR := by linarith only [eq.2]
  have kpos : 0 < DR * κ := mul_pos hD hκ
  have alo : (rLo a : ℝ) * DR ≤ (DR * A + 2 * DR) * DR := mul_le_mul_of_nonneg_right eA.1 hD.le
  have ahi : (DR * A + 2 * DR) * DR ≤ (rHi a : ℝ) * DR := mul_le_mul_of_nonneg_right eA.2 hD.le
  have es : Enc s σ := by
    have e : DR * σ * (DR * κ) = DR ^ 2 * (A - X * F) := by rw [← hσ]; ring
    have Tlo : -DR ≤ DR * σ := by linarith only [mul_le_mul_of_nonneg_left hσ1.1 hD.le]
    have Thi : DR * σ ≤ DR := by linarith only [mul_le_mul_of_nonneg_left hσ1.2 hD.le]
    constructor
    · have ρ : ((rLo a * DN + KD + BIG : Nat) : ℝ) - (pmaxN x f : ℝ) - 60 * DR ^ 2 ≤ DR * σ * (DR * κ) := by
        push_cast
        rw [DN_cast, KD_cast, BIG_cast, e]
        linarith only [alo, Pxf]
      exact lowB_sound t1' (rLo_lt s) ql qh Tlo k1 k2 kpos ρ
    · have ρ : DR * σ * (DR * κ) ≤ ((rHi a * DN + KD + BIG : Nat) : ℝ) - (pminN x f : ℝ) - 60 * DR ^ 2 := by
        push_cast
        rw [DN_cast, KD_cast, BIG_cast, e]
        linarith only [ahi, pxf]
      exact highB_sound t2' (rHi_lt hs) ql qh Thi k1 k2 kpos ρ
  refine ⟨es, ?_⟩
  have pyf := pminN_le hy hf eY eF
  have Pyf := le_pmaxN hy hf eY eF
  have phs := pminN_le hh hs eh es
  have Phs := le_pmaxN hh hs eh es
  have l1 : (rLo H : ℝ) - 2 * DR ≤ DR * θ := by linarith only [eH.1]
  have l2 : DR * θ ≤ (rHi H : ℝ) - 2 * DR := by linarith only [eH.2]
  have lpos : 0 < DR * θ := mul_pos hD hθ
  have blo : (rLo b : ℝ) * DR ≤ (DR * B + 2 * DR) * DR := mul_le_mul_of_nonneg_right eB.1 hD.le
  have bhi : (DR * B + 2 * DR) * DR ≤ (rHi b : ℝ) * DR := mul_le_mul_of_nonneg_right eB.2 hD.le
  have e : DR * τ * (DR * θ) = DR ^ 2 * (B - Y * F - η * σ) := by rw [← hτ]; ring
  have Tlo : -DR ≤ DR * τ := by linarith only [mul_le_mul_of_nonneg_left hτ1.1 hD.le]
  have Thi : DR * τ ≤ DR := by linarith only [mul_le_mul_of_nonneg_left hτ1.2 hD.le]
  constructor
  · have ρ : ((rLo b * DN + KD + 2 * BIG : Nat) : ℝ) - ((pmaxN y f + pmaxN h s : Nat) : ℝ) - 60 * DR ^ 2
        ≤ DR * τ * (DR * θ) := by
      push_cast
      rw [DN_cast, KD_cast, BIG_cast, e]
      linarith only [blo, Pyf, Phs]
    exact lowB_sound t3' (rLo_lt t) Hl Hh Tlo l1 l2 lpos ρ
  · have ρ : DR * τ * (DR * θ)
        ≤ ((rHi b * DN + KD + 2 * BIG : Nat) : ℝ) - ((pminN y f + pminN h s : Nat) : ℝ) - 60 * DR ^ 2 := by
      push_cast
      rw [DN_cast, KD_cast, BIG_cast, e]
      linarith only [bhi, pyf, phs]
    exact highB_sound t4' (rHi_lt ht) Hl Hh Thi l1 l2 lpos ρ

/-- Three coordinates of a unit vector in ranges on which `normB` excludes the norm one: a contradiction. -/
theorem normB_false {f s t : Nat} (hb : normB f s t = true) (hf : f < 2 ^ 104) (hs : s < 2 ^ 104)
    (ht : t < 2 ^ 104) {F σ τ : ℝ} (eF : Enc f F) (es : Enc s σ) (et : Enc t τ)
    (hn : F * F + σ * σ + τ * τ = 1) : False := by
  have hD := DR_pos
  have e : (DR * F) ^ 2 + (DR * σ) ^ 2 + (DR * τ) ^ 2 = DR ^ 2 := by
    have : (DR * F) ^ 2 + (DR * σ) ^ 2 + (DR * τ) ^ 2 = DR ^ 2 * (F * F + σ * σ + τ * τ) := by ring
    rw [this, hn, mul_one]
  rcases bor_true hb with h1 | h2
  · have n1 : DD + 1 ≤ msqN f + msqN s + msqN t := Nat.le_of_ble_eq_true h1
    have c1 : ((DD + 1 : Nat) : ℝ) ≤ ((msqN f + msqN s + msqN t : Nat) : ℝ) := by exact_mod_cast n1
    push_cast at c1
    rw [DD_cast] at c1
    linarith [msqN_enc eF, msqN_enc es, msqN_enc et]
  · have n2 : sqmaxN f + sqmaxN s + sqmaxN t + 1 ≤ DD + 3 * BIG := Nat.le_of_ble_eq_true h2
    have c2 : ((sqmaxN f + sqmaxN s + sqmaxN t + 1 : Nat) : ℝ) ≤ ((DD + 3 * BIG : Nat) : ℝ) := by
      exact_mod_cast n2
    push_cast at c2
    rw [DD_cast, BIG_cast] at c2
    linarith [le_sqmaxN hf eF, le_sqmaxN hs es, le_sqmaxN ht et]

/-- A claim that `dotB` accepts encloses the inner product of two vectors with coordinates in the ranges. -/
theorem dotB_sound {C old f1 s1 t1 f2 s2 t2 : Nat} (hb : dotB C old f1 s1 t1 f2 s2 t2 = true)
    (hf1 : f1 < 2 ^ 104) (hs1 : s1 < 2 ^ 104) (ht1 : t1 < 2 ^ 104) (hf2 : f2 < 2 ^ 104) (hs2 : s2 < 2 ^ 104)
    (ht2 : t2 < 2 ^ 104) {G F1 S1 T1 F2 S2 T2 : ℝ} (eo : Enc old G) (e1 : Enc f1 F1) (e2 : Enc s1 S1)
    (e3 : Enc t1 T1) (e4 : Enc f2 F2) (e5 : Enc s2 S2) (e6 : Enc t2 T2)
    (hG : G = F1 * F2 + S1 * S2 + T1 * T2) : Enc C G := by
  have hD := DR_pos
  obtain ⟨hl, hu⟩ := band_true hb
  have eG : DR * (DR * G) = DR * F1 * (DR * F2) + DR * S1 * (DR * S2) + DR * T1 * (DR * T2) := by
    rw [hG]; ring
  constructor
  · rcases bor_true hl with h1 | h2
    · have : (rLo C : ℝ) ≤ (rLo old : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h1
      linarith [eo.1]
    · have n : rLo C * DN + KD + 2 * BIG ≤ pminN f1 f2 + pminN s1 s2 + pminN t1 t2 := Nat.le_of_ble_eq_true h2
      have c : ((rLo C * DN + KD + 2 * BIG : Nat) : ℝ) ≤ ((pminN f1 f2 + pminN s1 s2 + pminN t1 t2 : Nat) : ℝ) := by
        exact_mod_cast n
      push_cast at c
      rw [DN_cast, KD_cast, BIG_cast] at c
      have p1 := pminN_le hf1 hf2 e1 e4
      have p2 := pminN_le hs1 hs2 e2 e5
      have p3 := pminN_le ht1 ht2 e3 e6
      have : (rLo C : ℝ) * DR ≤ (DR * G + 2 * DR) * DR := by linarith
      exact le_of_mul_le_mul_right this hD
  · rcases bor_true hu with h1 | h2
    · have : (rHi old : ℝ) ≤ (rHi C : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h1
      linarith [eo.2]
    · have n : pmaxN f1 f2 + pmaxN s1 s2 + pmaxN t1 t2 ≤ rHi C * DN + KD + 2 * BIG := Nat.le_of_ble_eq_true h2
      have c : ((pmaxN f1 f2 + pmaxN s1 s2 + pmaxN t1 t2 : Nat) : ℝ) ≤ ((rHi C * DN + KD + 2 * BIG : Nat) : ℝ) := by
        exact_mod_cast n
      push_cast at c
      rw [DN_cast, KD_cast, BIG_cast] at c
      have p1 := le_pmaxN hf1 hf2 e1 e4
      have p2 := le_pmaxN hs1 hs2 e2 e5
      have p3 := le_pmaxN ht1 ht2 e3 e6
      have : (DR * G + 2 * DR) * DR ≤ (rHi C : ℝ) * DR := by linarith
      exact le_of_mul_le_mul_right this hD

/-- The claim that `sigB` accepts encloses the second coordinate of a vertex. -/
theorem sigB_sound {x q f a s : Nat} (hb : sigB x q f a s = true) (hx : x < 2 ^ 104) (hq : q < 2 ^ 104)
    (hf : f < 2 ^ 104) (hs : s < 2 ^ 104) {X κ F A σ : ℝ} (eX : Enc x X) (eq : Enc q κ) (eF : Enc f F)
    (eA : Enc a A) (hκ : 0 < κ) (hσ : σ * κ = A - X * F) (hσ1 : -1 ≤ σ ∧ σ ≤ 1) : Enc s σ := by
  have hD := DR_pos
  obtain ⟨t1, t2⟩ := band_true hb
  have t1' : lowB (rLo s) (rLo q) (rHi q) (pmaxN x f) (rLo a * DN + KD + BIG) = true := t1
  have t2' : highB (rHi s) (rLo q) (rHi q) (rHi a * DN + KD + BIG) (pminN x f) = true := t2
  have ql := rLo_lt q
  have qh := rHi_lt hq
  have pxf := pminN_le hx hf eX eF
  have Pxf := le_pmaxN hx hf eX eF
  have k1 : (rLo q : ℝ) - 2 * DR ≤ DR * κ := by linarith only [eq.1]
  have k2 : DR * κ ≤ (rHi q : ℝ) - 2 * DR := by linarith only [eq.2]
  have kpos : 0 < DR * κ := mul_pos hD hκ
  have alo : (rLo a : ℝ) * DR ≤ (DR * A + 2 * DR) * DR := mul_le_mul_of_nonneg_right eA.1 hD.le
  have ahi : (DR * A + 2 * DR) * DR ≤ (rHi a : ℝ) * DR := mul_le_mul_of_nonneg_right eA.2 hD.le
  have e : DR * σ * (DR * κ) = DR ^ 2 * (A - X * F) := by rw [← hσ]; ring
  have Tlo : -DR ≤ DR * σ := by linarith only [mul_le_mul_of_nonneg_left hσ1.1 hD.le]
  have Thi : DR * σ ≤ DR := by linarith only [mul_le_mul_of_nonneg_left hσ1.2 hD.le]
  constructor
  · have ρ : ((rLo a * DN + KD + BIG : Nat) : ℝ) - (pmaxN x f : ℝ) - 60 * DR ^ 2 ≤ DR * σ * (DR * κ) := by
      push_cast
      rw [DN_cast, KD_cast, BIG_cast, e]
      linarith only [alo, Pxf]
    exact lowB_sound t1' (rLo_lt s) ql qh Tlo k1 k2 kpos ρ
  · have ρ : DR * σ * (DR * κ) ≤ ((rHi a * DN + KD + BIG : Nat) : ℝ) - (pminN x f : ℝ) - 60 * DR ^ 2 := by
      push_cast
      rw [DN_cast, KD_cast, BIG_cast, e]
      linarith only [ahi, pxf]
    exact highB_sound t2' (rHi_lt hs) ql qh Thi k1 k2 kpos ρ

/-- The claim that `rootB` accepts encloses the absolute value of the third coordinate of a unit vector, and
its upper end is at most one. -/
theorem rootB_sound {r f s : Nat} (hb : rootB r f s = true) (hr : r < 2 ^ 104) (hf : f < 2 ^ 104)
    (hs : s < 2 ^ 104) {F σ τ : ℝ} (eF : Enc f F) (es : Enc s σ) (hn : F * F + σ * σ + τ * τ = 1) :
    Enc r |τ| ∧ rHi r ≤ B1 + DN := by
  have hD := DR_pos
  obtain ⟨t1, r1⟩ := band_true hb
  obtain ⟨t2, r2⟩ := band_true r1
  obtain ⟨t3, r3⟩ := band_true r2
  obtain ⟨t4, t5⟩ := band_true r3
  have rl := rLo_lt r
  have rh := rHi_lt hr
  have a1 : (0 : ℝ) ≤ (rLo r : ℝ) - 2 * DR := by
    have : ((B1 : Nat) : ℝ) ≤ (rLo r : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true t1
    rw [B1_cast] at this
    linarith
  have a2 : (0 : ℝ) ≤ (rHi r : ℝ) - 2 * DR := by
    have : ((B1 : Nat) : ℝ) ≤ (rHi r : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true t2
    rw [B1_cast] at this
    linarith
  have sf := le_sqmaxN hf eF
  have mf := msqN_enc eF
  have ss := le_sqmaxN hs es
  have ms := msqN_enc es
  have e : (DR * τ) ^ 2 = DR ^ 2 - (DR * F) ^ 2 - (DR * σ) ^ 2 := by
    have : (DR * F) ^ 2 + (DR * σ) ^ 2 + (DR * τ) ^ 2 = DR ^ 2 * (F * F + σ * σ + τ * τ) := by ring
    rw [hn, mul_one] at this
    linarith
  have m0 : 0 ≤ DR * |τ| := mul_nonneg hD.le (abs_nonneg τ)
  have em : (DR * |τ|) ^ 2 = (DR * τ) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have n5 : DD + BIG ≤ pcN (rHi r) (rHi r) + msqN f + msqN s := Nat.le_of_ble_eq_true t5
  have c5 : ((DD + BIG : Nat) : ℝ) ≤ ((pcN (rHi r) (rHi r) + msqN f + msqN s : Nat) : ℝ) := by
    exact_mod_cast n5
  push_cast at c5
  rw [pcN_cast rh rh, DD_cast, BIG_cast] at c5
  have up : DR * |τ| ≤ (rHi r : ℝ) - 2 * DR := by
    by_contra hneg
    have hn' := not_le.mp hneg
    nlinarith [mul_pos (sub_pos.mpr hn') (by linarith : (0 : ℝ) < DR * |τ| + ((rHi r : ℝ) - 2 * DR))]
  have lo : (rLo r : ℝ) - 2 * DR ≤ DR * |τ| := by
    rcases bor_true t4 with h0 | h1
    · have e0 : rLo r = B1 := Nat.eq_of_beq_eq_true h0
      have c0 : (rLo r : ℝ) = 2 * DR := by rw [e0, B1_cast]
      linarith
    · have n4 : pcN (rLo r) (rLo r) + sqmaxN f + sqmaxN s ≤ DD + 3 * BIG := Nat.le_of_ble_eq_true h1
      have c4 : ((pcN (rLo r) (rLo r) + sqmaxN f + sqmaxN s : Nat) : ℝ) ≤ ((DD + 3 * BIG : Nat) : ℝ) := by
        exact_mod_cast n4
      push_cast at c4
      rw [pcN_cast rl rl, DD_cast, BIG_cast] at c4
      by_contra hneg
      have hn' := not_le.mp hneg
      nlinarith [mul_pos (sub_pos.mpr hn') (by linarith : (0 : ℝ) < (rLo r : ℝ) - 2 * DR + DR * |τ|)]
  exact ⟨⟨by linarith, by linarith⟩, Nat.le_of_ble_eq_true t3⟩

theorem rLo_negR (r : Nat) : rLo (negR r) = B2 - rHi r := by
  show (B2 - rHi r + (B2 - rLo r) * W52) % W52 = B2 - rHi r
  rw [Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold B2 W52; norm_num))

theorem rHi_negR (r : Nat) : rHi (negR r) = B2 - rLo r := by
  show (B2 - rHi r + (B2 - rLo r) * W52) / W52 = B2 - rLo r
  rw [Nat.add_mul_div_right _ _ (by unfold W52; norm_num : 0 < W52),
    Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by unfold B2 W52; norm_num)), Nat.zero_add]

theorem negR_lt (r : Nat) : negR r < 2 ^ 104 := by
  have h1 : B2 - rHi r ≤ B2 := Nat.sub_le _ _
  have h2 : (B2 - rLo r) * W52 ≤ B2 * W52 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have e : B2 + B2 * W52 < 2 ^ 104 := by unfold B2 W52; norm_num
  show B2 - rHi r + (B2 - rLo r) * W52 < 2 ^ 104
  omega

/-- The negatives of the numbers of a range whose upper end is at most one. -/
theorem enc_negR {r : Nat} {m : ℝ} (h : Enc r m) (hr : rHi r ≤ B1 + DN) : Enc (negR r) (-m) := by
  have hD := DR_pos
  obtain ⟨h1, h2⟩ := h
  have hle : rHi r ≤ B2 := le_trans hr (by unfold B1 DN B2; norm_num)
  constructor
  · rw [rLo_negR, Nat.cast_sub hle, B2_cast]
    linarith
  · rw [rHi_negR]
    have key : ((B2 : Nat) : ℝ) - (rLo r : ℝ) ≤ ((B2 - rLo r : Nat) : ℝ) := by
      rcases Nat.le_total (rLo r) B2 with hl | hl
      · rw [Nat.cast_sub hl]
      · rw [Nat.sub_eq_zero_of_le hl]
        have : ((B2 : Nat) : ℝ) ≤ (rLo r : ℝ) := by exact_mod_cast hl
        push_cast
        linarith
    rw [B2_cast] at key
    linarith

/-! ## Entries with coordinates -/

/-- The matrix of the inner products of the vectors `x`. -/
@[expose] def gmat (x : Nat → Fin 3 → ℝ) : Nat → Nat → ℝ := fun i j => dot3 (x i) (x j)

theorem gg_gmat {t : Nat} {x : Nat → Fin 3 → ℝ} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) {p : Nat}
    (hp : p < nv t) (q : Nat) : gg (gmat x) p q = dot3 (x p) (x q) := by
  unfold gg gmat
  split
  · rename_i h; rw [← h, hx p hp]
  · split
    · rfl
    · exact dot3_comm _ _

theorem cR_lt (X k : Nat) : cR X k < 2 ^ 104 := Nat.lt_of_le_of_lt Nat.and_le_right M104_lt

theorem ZERO2_lt : ZERO2 < 2 ^ 104 := by unfold ZERO2; norm_num

theorem rLo_zero : rLo ZERO2 = B1 := by decide +kernel

theorem rHi_zero : rHi ZERO2 = B1 := by decide +kernel

theorem enc_zero : Enc ZERO2 0 := by
  unfold Enc
  rw [rLo_zero, rHi_zero, B1_cast]
  constructor <;> linarith

/-! ## Three neighbours of a vertex: the claims -/

/-- If `l κ' ≤ T K` at both ends `κ'` of a range of the positive number `K`, then `l ≤ T`. -/
theorem quot_low {l klo khi T K : ℝ} (hK1 : klo ≤ K) (hK2 : K ≤ khi) (hK : 0 < K) (h1 : l * klo ≤ T * K)
    (h2 : l * khi ≤ T * K) : l ≤ T := by
  have key : l * K ≤ T * K := by
    rcases le_total 0 l with s | s
    · nlinarith only [mul_nonneg s (sub_nonneg.mpr hK2), h2]
    · nlinarith only [mul_nonneg (neg_nonneg.mpr s) (sub_nonneg.mpr hK1), h1]
  by_contra hn
  nlinarith only [mul_pos (sub_pos.mpr (not_le.mp hn)) hK, key]

/-- If `T K ≤ u κ'` at both ends `κ'` of a range of the positive number `K`, then `T ≤ u`. -/
theorem quot_high {u klo khi T K : ℝ} (hK1 : klo ≤ K) (hK2 : K ≤ khi) (hK : 0 < K) (h1 : T * K ≤ u * klo)
    (h2 : T * K ≤ u * khi) : T ≤ u := by
  have key : T * K ≤ u * K := by
    rcases le_total 0 u with s | s
    · nlinarith only [mul_nonneg s (sub_nonneg.mpr hK1), h1]
    · nlinarith only [mul_nonneg (neg_nonneg.mpr s) (sub_nonneg.mpr hK2), h2]
  by_contra hn
  nlinarith only [mul_pos (sub_pos.mpr (not_le.mp hn)) hK, key]

/-- The claim for `c²`. -/
theorem c2_enc {clo chi c2 : Nat} {c : ℝ} (hc0 : 0 ≤ c) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi)
    (t1 : Nat.ble (Nat.mul (rLo c2) DN) (Nat.add (Nat.mul clo clo) (Nat.mul B1 DN)) = true)
    (t2 : Nat.ble (Nat.add (Nat.mul chi chi) (Nat.mul B1 DN)) (Nat.mul (rHi c2) DN) = true) :
    Enc c2 (c ^ 2) := by
  have hD := DR_pos
  have n1 : rLo c2 * DN ≤ clo * clo + B1 * DN := Nat.le_of_ble_eq_true t1
  have n2 : chi * chi + B1 * DN ≤ rHi c2 * DN := Nat.le_of_ble_eq_true t2
  have c1 : ((rLo c2 * DN : Nat) : ℝ) ≤ ((clo * clo + B1 * DN : Nat) : ℝ) := by exact_mod_cast n1
  have c2' : ((chi * chi + B1 * DN : Nat) : ℝ) ≤ ((rHi c2 * DN : Nat) : ℝ) := by exact_mod_cast n2
  push_cast at c1 c2'
  rw [DN_cast, B1_cast] at c1 c2'
  have hclo : (0 : ℝ) ≤ clo := Nat.cast_nonneg _
  have hDc : (0 : ℝ) ≤ DR * c := mul_nonneg hD.le hc0
  have a1 : (clo : ℝ) * clo ≤ (DR * c) * (DR * c) := mul_le_mul h1 h1 hclo hDc
  have a2 : (DR * c) * (DR * c) ≤ (chi : ℝ) * chi := mul_le_mul h2 h2 hDc (le_trans hDc h2)
  constructor
  · have : (rLo c2 : ℝ) * DR ≤ (DR * c ^ 2 + 2 * DR) * DR := by linarith only [c1, a1]
    exact le_of_mul_le_mul_right this hD
  · have : (DR * c ^ 2 + 2 * DR) * DR ≤ (rHi c2 : ℝ) * DR := by linarith only [c2', a2]
    exact le_of_mul_le_mul_right this hD

theorem oneMinusB_sound {R xl xh : Nat} (h : oneMinusB R xl xh = true) {X : ℝ}
    (hX : (xl : ℝ) ≤ DR * X + 2 * DR ∧ DR * X + 2 * DR ≤ xh) : Enc R (1 - X) := by
  obtain ⟨t1, t2⟩ := band_true h
  have n1 : rLo R + xh ≤ DN + B2 := Nat.le_of_ble_eq_true t1
  have n2 : DN + B2 ≤ rHi R + xl := Nat.le_of_ble_eq_true t2
  have c1 : ((rLo R + xh : Nat) : ℝ) ≤ ((DN + B2 : Nat) : ℝ) := by exact_mod_cast n1
  have c2 : ((DN + B2 : Nat) : ℝ) ≤ ((rHi R + xl : Nat) : ℝ) := by exact_mod_cast n2
  push_cast at c1 c2
  rw [DN_cast, B2_cast] at c1 c2
  constructor <;> linarith only [c1, c2, hX.1, hX.2]

theorem circB_sound {R xl xh c2 : Nat} (h : circB R xl xh c2 = true) {X κ : ℝ}
    (hX : (xl : ℝ) ≤ DR * X + 2 * DR ∧ DR * X + 2 * DR ≤ xh) (ec : Enc c2 κ) : Enc R (1 + X - 2 * κ) := by
  obtain ⟨t1, t2⟩ := band_true h
  have n1 : rLo R + 2 * rHi c2 ≤ DN + xl + B2 := Nat.le_of_ble_eq_true t1
  have n2 : DN + xh + B2 ≤ rHi R + 2 * rLo c2 := Nat.le_of_ble_eq_true t2
  have c1 : ((rLo R + 2 * rHi c2 : Nat) : ℝ) ≤ ((DN + xl + B2 : Nat) : ℝ) := by exact_mod_cast n1
  have c2' : ((DN + xh + B2 : Nat) : ℝ) ≤ ((rHi R + 2 * rLo c2 : Nat) : ℝ) := by exact_mod_cast n2
  push_cast at c1 c2'
  rw [DN_cast, B2_cast] at c1 c2'
  constructor <;> linarith only [c1, c2', hX.1, hX.2, ec.1, ec.2]

theorem minusB_sound {R xl xh c2 : Nat} (h : minusB R xl xh c2 = true) {X κ : ℝ}
    (hX : (xl : ℝ) ≤ DR * X + 2 * DR ∧ DR * X + 2 * DR ≤ xh) (ec : Enc c2 κ) : Enc R (X - κ) := by
  obtain ⟨t1, t2⟩ := band_true h
  have n1 : rLo R + rHi c2 ≤ xl + B1 := Nat.le_of_ble_eq_true t1
  have n2 : xh + B1 ≤ rHi R + rLo c2 := Nat.le_of_ble_eq_true t2
  have c1 : ((rLo R + rHi c2 : Nat) : ℝ) ≤ ((xl + B1 : Nat) : ℝ) := by exact_mod_cast n1
  have c2' : ((xh + B1 : Nat) : ℝ) ≤ ((rHi R + rLo c2 : Nat) : ℝ) := by exact_mod_cast n2
  push_cast at c1 c2'
  rw [B1_cast] at c1 c2'
  constructor <;> linarith only [c1, c2', hX.1, hX.2, ec.1, ec.2]

/-- The claim for the absolute value of a number whose square is a product of two enclosed numbers. -/
theorem root2B_sound {p f g : Nat} (h : root2B p f g = true) (hp : p < 2 ^ 104) (hf : f < 2 ^ 104)
    (hg : g < 2 ^ 104) {F G d : ℝ} (ef : Enc f F) (eg : Enc g G) (hd : d ^ 2 = F * G) :
    Enc p |d| ∧ (0 : ℝ) ≤ (rLo p : ℝ) - 2 * DR := by
  have hD := DR_pos
  obtain ⟨t1, r1⟩ := band_true h
  obtain ⟨t2, r2⟩ := band_true r1
  obtain ⟨t3, t4⟩ := band_true r2
  have pl := rLo_lt p
  have ph := rHi_lt hp
  have a1 : (0 : ℝ) ≤ (rLo p : ℝ) - 2 * DR := by
    have : ((B1 : Nat) : ℝ) ≤ (rLo p : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true t1
    rw [B1_cast] at this; linarith only [this]
  have a2 : (0 : ℝ) ≤ (rHi p : ℝ) - 2 * DR := by
    have : ((B1 : Nat) : ℝ) ≤ (rHi p : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true t2
    rw [B1_cast] at this; linarith only [this]
  have hP0 : 0 ≤ DR * |d| := mul_nonneg hD.le (abs_nonneg d)
  have hP2 : (DR * |d|) ^ 2 = (DR * F) * (DR * G) := by rw [mul_pow, sq_abs, hd]; ring
  have lo := pminN_le hf hg ef eg
  have hi := le_pmaxN hf hg ef eg
  refine ⟨⟨?_, ?_⟩, a1⟩
  · rcases bor_true t3 with e | e
    · have e' : rLo p = B1 := Nat.eq_of_beq_eq_true e
      rw [e', B1_cast]; linarith only [hP0]
    · have n : pcN (rLo p) (rLo p) ≤ pminN f g := Nat.le_of_ble_eq_true e
      have c : (pcN (rLo p) (rLo p) : ℝ) ≤ (pminN f g : ℝ) := by exact_mod_cast n
      rw [pcN_cast pl pl] at c
      have : (rLo p : ℝ) - 2 * DR ≤ DR * |d| := by
        by_contra hn
        have := mul_self_lt_mul_self hP0 (not_le.mp hn)
        linarith only [this, c, lo, hP2]
      linarith only [this]
  · have n : pmaxN f g ≤ pcN (rHi p) (rHi p) := Nat.le_of_ble_eq_true t4
    have c : (pmaxN f g : ℝ) ≤ (pcN (rHi p) (rHi p) : ℝ) := by exact_mod_cast n
    rw [pcN_cast ph ph] at c
    have : DR * |d| ≤ (rHi p : ℝ) - 2 * DR := by
      by_contra hn
      have := mul_self_lt_mul_self a2 (not_le.mp hn)
      linarith only [this, c, hi, hP2]
    linarith only [this]

/-- The lower end of the claim for `w` with `w ρ = A B ± π χ`. -/
theorem wlowB_sound {pos : Bool} {l klo khi a b p q : Nat} (h1 : wlowB pos l klo a b p q = true)
    (h2 : wlowB pos l khi a b p q = true) (hl : l < 2 ^ 52) (hk1 : klo < 2 ^ 52) (hk2 : khi < 2 ^ 52)
    (ha : a < 2 ^ 104) (hb : b < 2 ^ 104) (hp : p < 2 ^ 104) (hq : q < 2 ^ 104) {A B π χ ρ w : ℝ}
    (ea : Enc a A) (eb : Enc b B) (ep : Enc p π) (eq : Enc q χ) (hπ : 0 ≤ π) (hχ : 0 ≤ χ)
    (hql : (0 : ℝ) ≤ (rLo q : ℝ) - 2 * DR)
    (hK1 : (klo : ℝ) - 2 * DR ≤ DR * ρ) (hK2 : DR * ρ ≤ (khi : ℝ) - 2 * DR) (hρ : 0 < ρ)
    (hrel : w * ρ = A * B + sg pos * (π * χ)) : (l : ℝ) ≤ DR * w + 2 * DR := by
  have hD := DR_pos
  have lo := pminN_le ha hb ea eb
  have e : DR * w * (DR * ρ) = DR * A * (DR * B) + sg pos * (DR * π * (DR * χ)) := by
    have : DR * w * (DR * ρ) = DR ^ 2 * (w * ρ) := by ring
    rw [this, hrel]; ring
  have hDπ : 0 ≤ DR * π := mul_nonneg hD.le hπ
  have hDχ : 0 ≤ DR * χ := mul_nonneg hD.le hχ
  have key : ∀ k : Nat, k < 2 ^ 52 → wlowB pos l k a b p q = true →
      ((l : ℝ) - 2 * DR) * ((k : ℝ) - 2 * DR) ≤ DR * w * (DR * ρ) := by
    intro k hk hw
    cases pos with
    | true =>
      have n : pcN l k + BIG ≤ pminN a b + pcN (rLo p) (rLo q) := Nat.le_of_ble_eq_true hw
      have c : ((pcN l k + BIG : Nat) : ℝ) ≤ ((pminN a b + pcN (rLo p) (rLo q) : Nat) : ℝ) := by
        exact_mod_cast n
      push_cast at c
      rw [pcN_cast hl hk, pcN_cast (rLo_lt p) (rLo_lt q), BIG_cast] at c
      have m : ((rLo p : ℝ) - 2 * DR) * ((rLo q : ℝ) - 2 * DR) ≤ DR * π * (DR * χ) :=
        mul_le_mul (by linarith only [ep.1]) (by linarith only [eq.1]) hql hDπ
      rw [e, sg_true, one_mul]
      linarith only [c, lo, m]
    | false =>
      have n : pcN l k + pcN (rHi p) (rHi q) ≤ pminN a b + BIG := Nat.le_of_ble_eq_true hw
      have c : ((pcN l k + pcN (rHi p) (rHi q) : Nat) : ℝ) ≤ ((pminN a b + BIG : Nat) : ℝ) := by
        exact_mod_cast n
      push_cast at c
      rw [pcN_cast hl hk, pcN_cast (rHi_lt hp) (rHi_lt hq), BIG_cast] at c
      have m : DR * π * (DR * χ) ≤ ((rHi p : ℝ) - 2 * DR) * ((rHi q : ℝ) - 2 * DR) :=
        mul_le_mul (by linarith only [ep.2]) (by linarith only [eq.2]) hDχ (by linarith only [ep.2, hDπ])
      rw [e, sg_false]
      linarith only [c, lo, m]
  have := quot_low hK1 hK2 (mul_pos hD hρ) (key klo hk1 h1) (key khi hk2 h2)
  linarith only [this]

/-- The upper end of the claim for `w`. -/
theorem whighB_sound {pos : Bool} {u klo khi a b p q : Nat} (h1 : whighB pos u klo a b p q = true)
    (h2 : whighB pos u khi a b p q = true) (hu : u < 2 ^ 52) (hk1 : klo < 2 ^ 52) (hk2 : khi < 2 ^ 52)
    (ha : a < 2 ^ 104) (hb : b < 2 ^ 104) (hp : p < 2 ^ 104) (hq : q < 2 ^ 104) {A B π χ ρ w : ℝ}
    (ea : Enc a A) (eb : Enc b B) (ep : Enc p π) (eq : Enc q χ) (hπ : 0 ≤ π) (hχ : 0 ≤ χ)
    (hql : (0 : ℝ) ≤ (rLo q : ℝ) - 2 * DR)
    (hK1 : (klo : ℝ) - 2 * DR ≤ DR * ρ) (hK2 : DR * ρ ≤ (khi : ℝ) - 2 * DR) (hρ : 0 < ρ)
    (hrel : w * ρ = A * B + sg pos * (π * χ)) : DR * w + 2 * DR ≤ (u : ℝ) := by
  have hD := DR_pos
  have hi := le_pmaxN ha hb ea eb
  have e : DR * w * (DR * ρ) = DR * A * (DR * B) + sg pos * (DR * π * (DR * χ)) := by
    have : DR * w * (DR * ρ) = DR ^ 2 * (w * ρ) := by ring
    rw [this, hrel]; ring
  have hDπ : 0 ≤ DR * π := mul_nonneg hD.le hπ
  have hDχ : 0 ≤ DR * χ := mul_nonneg hD.le hχ
  have key : ∀ k : Nat, k < 2 ^ 52 → whighB pos u k a b p q = true →
      DR * w * (DR * ρ) ≤ ((u : ℝ) - 2 * DR) * ((k : ℝ) - 2 * DR) := by
    intro k hk hw
    cases pos with
    | true =>
      have n : pmaxN a b + pcN (rHi p) (rHi q) ≤ pcN u k + BIG := Nat.le_of_ble_eq_true hw
      have c : ((pmaxN a b + pcN (rHi p) (rHi q) : Nat) : ℝ) ≤ ((pcN u k + BIG : Nat) : ℝ) := by
        exact_mod_cast n
      push_cast at c
      rw [pcN_cast hu hk, pcN_cast (rHi_lt hp) (rHi_lt hq), BIG_cast] at c
      have m : DR * π * (DR * χ) ≤ ((rHi p : ℝ) - 2 * DR) * ((rHi q : ℝ) - 2 * DR) :=
        mul_le_mul (by linarith only [ep.2]) (by linarith only [eq.2]) hDχ (by linarith only [ep.2, hDπ])
      rw [e, sg_true, one_mul]
      linarith only [c, hi, m]
    | false =>
      have n : pmaxN a b + BIG ≤ pcN u k + pcN (rLo p) (rLo q) := Nat.le_of_ble_eq_true hw
      have c : ((pmaxN a b + BIG : Nat) : ℝ) ≤ ((pcN u k + pcN (rLo p) (rLo q) : Nat) : ℝ) := by
        exact_mod_cast n
      push_cast at c
      rw [pcN_cast hu hk, pcN_cast (rLo_lt p) (rLo_lt q), BIG_cast] at c
      have m : ((rLo p : ℝ) - 2 * DR) * ((rLo q : ℝ) - 2 * DR) ≤ DR * π * (DR * χ) :=
        mul_le_mul (by linarith only [ep.1]) (by linarith only [eq.1]) hql hDπ
      rw [e, sg_false]
      linarith only [c, hi, m]
  have := quot_high hK1 hK2 (mul_pos hD hρ) (key klo hk1 h1) (key khi hk2 h2)
  linarith only [this]

/-- **The claims of an entry for three neighbours.** The numbers `X`, `Y` lie between the given end points,
`d₁² = (1 - X)(1 + X - 2c²)`, `d₂² = (1 - Y)(1 + Y - 2c²)`, the product `d₁ d₂` has the sign of `pos`, and
`(1 - c²)(Z - c²) = (X - c²)(Y - c²) + d₁ d₂` with `Z = ± G`. Then the claim `C` encloses `G`. -/
theorem nbB_sound {clo chi : Nat} {pos st : Bool} {xl xh yl yh C old c2 r fx gx fy gy a b p q w : Nat}
    (hb : nbB clo chi pos st xl xh yl yh C old c2 r fx gx fy gy a b p q w = true)
    (hr : r < 2 ^ 104) (hfx : fx < 2 ^ 104) (hgx : gx < 2 ^ 104) (hfy : fy < 2 ^ 104)
    (hgy : gy < 2 ^ 104) (ha : a < 2 ^ 104) (hb' : b < 2 ^ 104) (hp : p < 2 ^ 104) (hq : q < 2 ^ 104)
    (hw : w < 2 ^ 104) {c X Y d1 d2 G : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h1 : (clo : ℝ) ≤ DR * c)
    (h2 : DR * c ≤ chi) (hX : (xl : ℝ) ≤ DR * X + 2 * DR ∧ DR * X + 2 * DR ≤ xh)
    (hY : (yl : ℝ) ≤ DR * Y + 2 * DR ∧ DR * Y + 2 * DR ≤ yh)
    (hd1 : d1 ^ 2 = (1 - X) * (1 + X - 2 * c ^ 2)) (hd2 : d2 ^ 2 = (1 - Y) * (1 + Y - 2 * c ^ 2))
    (hrel : (1 - c ^ 2) * (sg st * G - c ^ 2) = (X - c ^ 2) * (Y - c ^ 2) + d1 * d2)
    (hsign : 0 ≤ sg pos * (d1 * d2)) (hG1 : -1 ≤ G) (hG2 : G ≤ 1) (eo : Enc old G) : Enc C G := by
  have hD := DR_pos
  obtain ⟨t1, s1⟩ := band_true hb
  obtain ⟨t2, s2⟩ := band_true s1
  obtain ⟨t3, s3⟩ := band_true s2
  obtain ⟨t4, s4⟩ := band_true s3
  obtain ⟨t5, s5⟩ := band_true s4
  obtain ⟨t6, s6⟩ := band_true s5
  obtain ⟨t7, s7⟩ := band_true s6
  obtain ⟨t8, s8⟩ := band_true s7
  obtain ⟨t9, s9⟩ := band_true s8
  obtain ⟨t10, s10⟩ := band_true s9
  obtain ⟨t11, s11⟩ := band_true s10
  obtain ⟨t12, s12⟩ := band_true s11
  obtain ⟨t13, s13⟩ := band_true s12
  obtain ⟨t14, s14⟩ := band_true s13
  obtain ⟨t15, s15⟩ := band_true s14
  obtain ⟨t16, t17⟩ := band_true s15
  clear hb s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
  -- the claims
  have ec := c2_enc hc0 h1 h2 t1 t2
  have er : Enc r (1 - c ^ 2) := by
    have n1 : rLo r + rHi c2 ≤ DN + B2 := Nat.le_of_ble_eq_true t3
    have n2 : DN + B2 ≤ rHi r + rLo c2 := Nat.le_of_ble_eq_true t4
    have c1 : ((rLo r + rHi c2 : Nat) : ℝ) ≤ ((DN + B2 : Nat) : ℝ) := by exact_mod_cast n1
    have c2' : ((DN + B2 : Nat) : ℝ) ≤ ((rHi r + rLo c2 : Nat) : ℝ) := by exact_mod_cast n2
    push_cast at c1 c2'
    rw [DN_cast, B2_cast] at c1 c2'
    constructor <;> linarith only [c1, c2', ec.1, ec.2]
  have hρ : 0 < 1 - c ^ 2 := by
    have : ((B1 + 1 : Nat) : ℝ) ≤ (rLo r : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true t5
    push_cast at this
    rw [B1_cast] at this
    have h' : 0 < DR * (1 - c ^ 2) := by linarith only [this, er.1]
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hD.le (not_lt.mp hn)
    linarith only [this, h']
  have efx := oneMinusB_sound t6 hX
  have egx := circB_sound t7 hX ec
  have efy := oneMinusB_sound t8 hY
  have egy := circB_sound t9 hY ec
  have ea := minusB_sound t10 hX ec
  have eb := minusB_sound t11 hY ec
  obtain ⟨ep, _⟩ := root2B_sound t12 hp hfx hgx efx egx hd1
  obtain ⟨eq, hql⟩ := root2B_sound t13 hq hfy hgy efy egy hd2
  -- the product of the two determinants
  have hprod : d1 * d2 = sg pos * (|d1| * |d2|) := by
    rw [← abs_mul]
    cases pos with
    | true => rw [sg_true, one_mul] at hsign ⊢; exact (abs_of_nonneg hsign).symm
    | false =>
      rw [sg_false] at hsign ⊢
      rw [abs_of_nonpos (by linarith only [hsign])]; ring
  have hwrel : (sg st * G - c ^ 2) * (1 - c ^ 2) = (X - c ^ 2) * (Y - c ^ 2) + sg pos * (|d1| * |d2|) := by
    rw [← hprod, ← hrel]; ring
  have hZ := sg_bounds st hG1 hG2
  have hc2le : c ^ 2 ≤ 1 := by nlinarith only [hc0, hc1]
  have hc2ge : 0 ≤ c ^ 2 := sq_nonneg c
  have k1 : (rLo r : ℝ) - 2 * DR ≤ DR * (1 - c ^ 2) := by linarith only [er.1]
  have k2 : DR * (1 - c ^ 2) ≤ (rHi r : ℝ) - 2 * DR := by linarith only [er.2]
  -- the claim for `w`
  have wlo : (rLo w : ℝ) ≤ DR * (sg st * G - c ^ 2) + 2 * DR := by
    rcases bor_true t14 with e | e
    · have e' : rLo w = 0 := Nat.eq_of_beq_eq_true e
      rw [e']
      push_cast
      nlinarith only [hZ.1, hc2le, hD]
    · obtain ⟨e1, e2⟩ := band_true e
      exact wlowB_sound e1 e2 (rLo_lt w) (rLo_lt r) (rHi_lt hr) ha hb' hp hq ea eb ep eq (abs_nonneg _)
        (abs_nonneg _) hql k1 k2 hρ hwrel
  have whi : DR * (sg st * G - c ^ 2) + 2 * DR ≤ (rHi w : ℝ) := by
    rcases bor_true t15 with e | e
    · have : ((B1 + DN : Nat) : ℝ) ≤ (rHi w : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true e
      push_cast at this
      rw [B1_cast, DN_cast] at this
      nlinarith only [hZ.2, hc2ge, hD, this]
    · obtain ⟨e1, e2⟩ := band_true e
      exact whighB_sound e1 e2 (rHi_lt hw) (rLo_lt r) (rHi_lt hr) ha hb' hp hq ea eb ep eq (abs_nonneg _)
        (abs_nonneg _) hql k1 k2 hρ hwrel
  -- the claim for the inner product
  obtain ⟨o1, o2⟩ := signed_enc eo hG2 st
  refine enc_of_signed hG2 st ?_ ?_
  · rcases bor_true t16 with e | e
    · have : (slo st C : ℝ) ≤ slo st old := by exact_mod_cast Nat.le_of_ble_eq_true e
      linarith only [this, o1]
    · have n : slo st C + B1 ≤ rLo c2 + rLo w := Nat.le_of_ble_eq_true e
      have c' : ((slo st C + B1 : Nat) : ℝ) ≤ ((rLo c2 + rLo w : Nat) : ℝ) := by exact_mod_cast n
      push_cast at c'
      rw [B1_cast] at c'
      linarith only [c', ec.1, wlo]
  · rcases bor_true t17 with e | e
    · have : (shi st old : ℝ) ≤ shi st C := by exact_mod_cast Nat.le_of_ble_eq_true e
      linarith only [this, o2]
    · have n : rHi c2 + rHi w ≤ shi st C + B1 := Nat.le_of_ble_eq_true e
      have c' : ((rHi c2 + rHi w : Nat) : ℝ) ≤ ((shi st C + B1 : Nat) : ℝ) := by exact_mod_cast n
      push_cast at c'
      rw [B1_cast] at c'
      linarith only [c', ec.2, whi]

/-! ## Negative quadrilaterals: the test -/

/-- The diagonals of a negative quadrilateral cannot lie in ranges on which `nqCore` separates the two sides of
their relation. -/
theorem nqCore_false {clo chi x y : Nat} (hb : nqCore clo chi x y = true) (hx : x < 2 ^ 104) (hy : y < 2 ^ 104)
    {c X Y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (eX : Enc x X)
    (eY : Enc y Y) (hX : X ^ 2 ≤ 1) (hY : Y ^ 2 ≤ 1)
    (hrel : (1 - X ^ 2) * (1 - Y ^ 2) = 4 * c ^ 2 * (1 - c ^ 2)) : False := by
  have hD := DR_pos
  have hD2 : 0 < DR ^ 2 := by positivity
  -- the four numbers at the scale `2^96`
  have hA0 : 0 ≤ DR ^ 2 * (1 - X ^ 2) := mul_nonneg hD2.le (by linarith only [hX])
  have hB0 : 0 ≤ DR ^ 2 * (1 - Y ^ 2) := mul_nonneg hD2.le (by linarith only [hY])
  have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hc0, hc1]
  have hR0 : 0 ≤ DR ^ 2 * (1 - c ^ 2) := mul_nonneg hD2.le (by linarith only [hc2])
  have hDc : (0 : ℝ) ≤ DR * c := mul_nonneg hD.le hc0
  have hclo : (0 : ℝ) ≤ clo := Nat.cast_nonneg _
  have a1 : (clo : ℝ) * clo ≤ (DR * c) * (DR * c) := mul_le_mul h1 h1 hclo hDc
  have a2 : (DR * c) * (DR * c) ≤ (chi : ℝ) * chi := mul_le_mul h2 h2 hDc (le_trans hDc h2)
  have hkey : (DR ^ 2 * (1 - X ^ 2)) * (DR ^ 2 * (1 - Y ^ 2))
      = 4 * ((DR * c) * (DR * c)) * (DR ^ 2 * (1 - c ^ 2)) := by
    have : (DR ^ 2 * (1 - X ^ 2)) * (DR ^ 2 * (1 - Y ^ 2)) = DR ^ 4 * ((1 - X ^ 2) * (1 - Y ^ 2)) := by ring
    rw [this, hrel]; ring
  have mx := msqN_enc eX
  have my := msqN_enc eY
  have sx := le_sqmaxN hx eX
  have sy := le_sqmaxN hy eY
  rcases bor_true hb with h | h
  · -- the left side is smaller
    have n : (DD - msqN x) * (DD - msqN y) + 1 ≤ 4 * (clo * clo) * (DD - chi * chi) := Nat.le_of_ble_eq_true h
    have cst : (((DD - msqN x) * (DD - msqN y) + 1 : Nat) : ℝ) ≤ ((4 * (clo * clo) * (DD - chi * chi) : Nat) : ℝ) := by
      exact_mod_cast n
    push_cast at cst
    have u1 := cast_tsub_ge DD (msqN x)
    have u2 := cast_tsub_ge DD (msqN y)
    rw [DD_cast] at u1 u2
    have A1 : DR ^ 2 * (1 - X ^ 2) ≤ ((DD - msqN x : Nat) : ℝ) := by linarith only [u1, mx]
    have B1' : DR ^ 2 * (1 - Y ^ 2) ≤ ((DD - msqN y : Nat) : ℝ) := by linarith only [u2, my]
    have AB := mul_le_mul A1 B1' hB0 (le_trans hA0 A1)
    have R1 : ((DD - chi * chi : Nat) : ℝ) ≤ DR ^ 2 * (1 - c ^ 2) := by
      rcases Nat.le_total (chi * chi) DD with hle | hle
      · rw [Nat.cast_sub hle, DD_cast]; push_cast; linarith only [a2]
      · rw [Nat.sub_eq_zero_of_le hle]; push_cast; exact hR0
    have CR : (4 * ((clo : ℝ) * clo)) * ((DD - chi * chi : Nat) : ℝ)
        ≤ (4 * ((DR * c) * (DR * c))) * (DR ^ 2 * (1 - c ^ 2)) :=
      mul_le_mul (by linarith only [a1]) R1 (Nat.cast_nonneg _) (by positivity)
    linarith only [cst, AB, CR, hkey]
  · -- the left side is larger
    have n : 4 * (chi * chi) * (DD - clo * clo) + 1 ≤ (DD + BIG - sqmaxN x) * (DD + BIG - sqmaxN y) :=
      Nat.le_of_ble_eq_true h
    have cst : ((4 * (chi * chi) * (DD - clo * clo) + 1 : Nat) : ℝ)
        ≤ (((DD + BIG - sqmaxN x) * (DD + BIG - sqmaxN y) : Nat) : ℝ) := by exact_mod_cast n
    push_cast at cst
    have A1 : ((DD + BIG - sqmaxN x : Nat) : ℝ) ≤ DR ^ 2 * (1 - X ^ 2) := by
      rcases Nat.le_total (sqmaxN x) (DD + BIG) with hle | hle
      · rw [Nat.cast_sub hle]; push_cast; rw [DD_cast, BIG_cast]; linarith only [sx]
      · rw [Nat.sub_eq_zero_of_le hle]; push_cast; exact hA0
    have B1' : ((DD + BIG - sqmaxN y : Nat) : ℝ) ≤ DR ^ 2 * (1 - Y ^ 2) := by
      rcases Nat.le_total (sqmaxN y) (DD + BIG) with hle | hle
      · rw [Nat.cast_sub hle]; push_cast; rw [DD_cast, BIG_cast]; linarith only [sy]
      · rw [Nat.sub_eq_zero_of_le hle]; push_cast; exact hB0
    have AB := mul_le_mul A1 B1' (Nat.cast_nonneg _) hA0
    have u := cast_tsub_ge DD (clo * clo)
    rw [DD_cast] at u
    push_cast at u
    have R1 : DR ^ 2 * (1 - c ^ 2) ≤ ((DD - clo * clo : Nat) : ℝ) := by linarith only [u, a1]
    have CR : (4 * ((DR * c) * (DR * c))) * (DR ^ 2 * (1 - c ^ 2))
        ≤ (4 * ((chi : ℝ) * chi)) * ((DD - clo * clo : Nat) : ℝ) :=
      mul_le_mul (by linarith only [a2]) R1 hR0 (by positivity)
    linarith only [cst, AB, CR, hkey]

/-! ## Signs -/

/-- A determinant with the sign `(-1)^s`, times `(-1)^(s+1)`, is negative. -/
theorem signIs_neg {s : Nat} {d : ℝ} (h : SignIs s d) : sgnR (s + 1) * d < 0 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have e : sgnR (0 + 1) = -1 := by unfold sgnR; norm_num
    rw [e]; linarith only [h]
  · have e : sgnR (1 + 1) = 1 := by unfold sgnR; norm_num
    rw [e]; linarith only [h]

/-- The sign of the product of two determinants with the signs `p₁ - 1` and `p₂ - 1`, times `(-1)^n`. -/
theorem sign_prod {p1 p2 : Nat} (n : Nat) {d1 d2 : ℝ} (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (h1 : SignIs (p1 - 1) d1)
    (h2 : SignIs (p2 - 1) d2) : 0 < sg (evenB (p1 + p2 + n)) * (sgnR n * (d1 * d2)) := by
  have a1 := signIs_neg h1
  have a2 := signIs_neg h2
  rw [Nat.sub_add_cancel hp1] at a1
  rw [Nat.sub_add_cancel hp2] at a2
  have e : sg (evenB (p1 + p2 + n)) * (sgnR n * (d1 * d2)) = (sgnR p1 * d1) * (sgnR p2 * d2) := by
    rw [sg_even, sgnR_add, sgnR_add]
    have := sgnR_sq n
    linear_combination (sgnR p1 * sgnR p2 * d1 * d2) * this
  rw [e]
  exact mul_pos_of_neg_of_neg a1 a2

section Coord

variable {t : Nat} {x : Nat → Fin 3 → ℝ} {S : Nat}

/-- The test of an entry with coordinates: its result is no contradiction, and an accepted claim encloses the
inner product of its pair. -/
theorem frameStep_ok (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hI : SInv t (gmat x) S) (X : Nat) :
    StepOk t (gmat x) (xC (Nat.land X M180)) (frameStep t X S) := by
  have hI' : ∀ p q, p < nv t → q < nv t → Enc (slot S p q) (dot3 (x p) (x q)) := by
    intro p q hp hq
    have := hI p q hp hq
    rwa [gg_gmat hx hp] at this
  unfold frameStep
  cases hpre : coordPre t X S with
  | false => exact stepOk_zero
  | true =>
    obtain ⟨a1, r1⟩ := band_true hpre
    obtain ⟨a2, r2⟩ := band_true r1
    obtain ⟨a3, r3⟩ := band_true r2
    obtain ⟨a4, r4⟩ := band_true r3
    obtain ⟨hfr, hvi⟩ := band_true r4
    have hu : cU X < nv t := Nat.le_of_ble_eq_true a1
    have hv : cV X < nv t := Nat.le_of_ble_eq_true a2
    have hw : cW X < nv t := Nat.le_of_ble_eq_true a3
    have hi : cI X < nv t := Nat.le_of_ble_eq_true a4
    have hU := hx _ hu
    have hV := hx _ hv
    have hW := hx _ hw
    have hA := hx _ hi
    -- the frame
    have hgram : 0 ≤ 1 + 2 * dot3 (x (cU X)) (x (cV X)) * dot3 (x (cU X)) (x (cW X)) * dot3 (x (cV X)) (x (cW X))
        - dot3 (x (cU X)) (x (cV X)) ^ 2 - dot3 (x (cU X)) (x (cW X)) ^ 2 - dot3 (x (cV X)) (x (cW X)) ^ 2 := by
      have := gram3_nonneg (x (cU X)) (x (cV X)) (x (cW X))
      rw [hU, hV, hW] at this
      linarith
    obtain ⟨κ, η, θ, hκ, hκ2, hη, hθ, hθ2, eq, eh, eH⟩ := frameB_sound hfr (slot_lt _ _ _) (slot_lt _ _ _)
      (cR_lt _ _) (cR_lt _ _) (cR_lt _ _) (hI' _ _ hu hv) (hI' _ _ hu hw) (hI' _ _ hv hw) hgram
    obtain ⟨σ, τ, hσ, hτ, hdot⟩ := frame_coords hU hV hW hκ hκ2 hη hθ hθ2
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hθ0 : θ ≠ 0 := hθ.ne'
    -- the coordinates of a unit vector lie in `[-1, 1]`
    have unit : ∀ B, dot3 B B = 1 → (-1 ≤ σ B ∧ σ B ≤ 1) ∧ (-1 ≤ τ B ∧ τ B ≤ 1) := by
      intro B hB
      have h := hdot B B
      rw [hB] at h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        nlinarith [mul_self_nonneg (dot3 B (x (cU X))), mul_self_nonneg (σ B), mul_self_nonneg (τ B),
          mul_self_nonneg (σ B - 1), mul_self_nonneg (σ B + 1), mul_self_nonneg (τ B - 1),
          mul_self_nonneg (τ B + 1)]
    -- the vertex `i`
    obtain ⟨esi, eti⟩ := vertB_sound hvi (slot_lt _ _ _) (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (cR_lt _ _)
      (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (hI' _ _ hu hv) (hI' _ _ hu hw) eq eh eH (hI' _ _ hi hu)
      (hI' _ _ hi hv) (hI' _ _ hi hw) hκ hθ (hσ _) (hτ _) (unit _ hA).1 (unit _ hA).2
    cases hk : Nat.beq (Nat.land X 15) 14 with
    | true =>
      cases hn : normB (slot S (cI X) (cU X)) (cR X 3) (cR X 4) with
      | false => exact stepOk_zero
      | true =>
        have h := hdot (x (cI X)) (x (cI X))
        rw [hA] at h
        exact (normB_false hn (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (hI' _ _ hi hu) esi eti h.symm).elim
    | false =>
      show StepOk t (gmat x) (xC (Nat.land X M180)) (dotStep t X S)
      unfold dotStep
      cases hm0 : Nat.beq (cM X) 0 with
      | true =>
        refine verdict_ok (fun hok _ => ?_)
        obtain ⟨b1, s1⟩ := band_true hok
        obtain ⟨hvj, hd⟩ := band_true s1
        have hj : cJ X < nv t := by have : cJ X + 1 ≤ nv t := Nat.le_of_ble_eq_true b1; omega
        have hB := hx _ hj
        obtain ⟨esj, etj⟩ := vertB_sound hvj (slot_lt _ _ _) (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _)
          (cR_lt _ _) (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (hI' _ _ hu hv) (hI' _ _ hu hw) eq eh eH
          (hI' _ _ hj hu) (hI' _ _ hj hv) (hI' _ _ hj hw) hκ hθ (hσ _) (hτ _) (unit _ hB).1 (unit _ hB).2
        refine ⟨hi, hj, ?_⟩
        rw [gg_gmat hx hi]
        exact dotB_sound hd (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _)
          (hI' _ _ hi hj) (hI' _ _ hi hu) esi eti (hI' _ _ hj hu) esj etj (hdot _ _)
      | false =>
        cases hm1 : band (Nat.beq (cM X) 1) (Nat.beq (cJ X) (cV X)) with
        | true =>
          refine verdict_ok (fun hd _ => ?_)
          have ej : cJ X = cV X := Nat.eq_of_beq_eq_true (band_true hm1).2
          rw [ej] at hd ⊢
          -- the coordinates of the second vertex of the frame
          have sV : σ (x (cV X)) = κ := by
            have h := hσ (x (cV X))
            rw [hV, dot3_comm (x (cV X)) (x (cU X))] at h
            exact mul_right_cancel₀ hκ0 (by rw [h]; linear_combination -hκ2)
          have tV : τ (x (cV X)) = 0 := by
            have h := hτ (x (cV X))
            rw [sV, dot3_comm (x (cV X)) (x (cU X))] at h
            exact (mul_eq_zero.mp (by rw [h]; linear_combination -hη)).resolve_right hθ0
          refine ⟨hi, hv, ?_⟩
          rw [gg_gmat hx hi]
          refine dotB_sound hd (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (slot_lt _ _ _) (cR_lt _ _) ZERO2_lt
            (hI' _ _ hi hv) (hI' _ _ hi hu) esi eti (hI' _ _ hu hv) eq enc_zero ?_
          have h := hdot (x (cI X)) (x (cV X))
          rw [sV, tV, dot3_comm (x (cV X)) (x (cU X))] at h
          exact h
        | false =>
          cases hm2 : band (Nat.beq (cM X) 2) (Nat.beq (cJ X) (cW X)) with
          | false => exact stepOk_zero
          | true =>
            refine verdict_ok (fun hd _ => ?_)
            have ej : cJ X = cW X := Nat.eq_of_beq_eq_true (band_true hm2).2
            rw [ej] at hd ⊢
            -- the coordinates of the third vertex of the frame
            have sW : σ (x (cW X)) = η := by
              have h := hσ (x (cW X))
              rw [dot3_comm (x (cW X)) (x (cV X)), dot3_comm (x (cW X)) (x (cU X))] at h
              exact mul_right_cancel₀ hκ0 (by rw [h, hη])
            have tW : τ (x (cW X)) = θ := by
              have h := hτ (x (cW X))
              rw [sW, hW, dot3_comm (x (cW X)) (x (cU X))] at h
              exact mul_right_cancel₀ hθ0 (by rw [h]; linear_combination -hθ2)
            refine ⟨hi, hw, ?_⟩
            rw [gg_gmat hx hi]
            refine dotB_sound hd (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _)
              (hI' _ _ hi hw) (hI' _ _ hi hu) esi eti (hI' _ _ hu hw) eh eH ?_
            have h := hdot (x (cI X)) (x (cW X))
            rw [sW, tW, dot3_comm (x (cW X)) (x (cU X))] at h
            exact h

/-- The hypothesis on the derivation of orientations: with the flag, the vectors realize the constraints of
the map, and every entry of the derivation is a sign that follows from the constraints. -/
@[expose] def OriOk (ori : Bool) (L mo t : Nat) (x : Nat → Fin 3 → ℝ) : Prop :=
  ori = true → Realizes true t x ∧
    ∀ k, k < mo → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k))

/-- Kind 15, subkind 0: three neighbours of a vertex. -/
theorem nbStep_ok {P : GPar} {c : ℝ} {clo chi L mo : Nat} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1)
    (hR : Realizes true t x)
    (hL : ∀ k, k < mo → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (hS : GramSat P t c (gmat x)) (hI : SInv t (gmat x) S) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t)
    (X : Nat) : StepOk t (gmat x) (xC (Nat.land X M180)) (nbStep L mo t clo chi X S) := by
  have hI' : ∀ p q, p < nv t → q < nv t → Enc (slot S p q) (dot3 (x p) (x q)) := by
    intro p q hp hq
    have := hI p q hp hq
    rwa [gg_gmat hx hp] at this
  have gb : ∀ p q, p < nv t → q < nv t → -1 ≤ dot3 (x p) (x q) ∧ dot3 (x p) (x q) ≤ 1 := by
    intro p q hp hq
    have := gg_one hS hc1 hp hq
    rwa [gg_gmat hx hp] at this
  unfold nbStep
  cases hpre : band (dartB t (xA X)) (band (dartB t (xB X)) (band (dartB t (cD X))
      (band (Nat.beq (Nat.div (xB X) 24) (Nat.div (xA X) 24))
        (band (Nat.beq (Nat.div (cD X) 24) (Nat.div (xA X) 24))
          (band (Nat.ble (Nat.add (cE1 X) 1) mo) (band (Nat.ble (Nat.add (cE2 X) 1) mo)
            (band (Nat.ble 1 (prem (ent L (cE1 X)) (Nat.div (xA X) 24) (hd (xA X)) (hd (xB X))))
              (Nat.ble 1 (prem (ent L (cE2 X)) (Nat.div (xA X) 24) (hd (xA X)) (hd (cD X))))))))))) with
  | false => exact stepOk_zero
  | true =>
    obtain ⟨d1, r1⟩ := band_true hpre
    obtain ⟨d2, r2⟩ := band_true r1
    obtain ⟨d3, r3⟩ := band_true r2
    obtain ⟨d4, r4⟩ := band_true r3
    obtain ⟨d5, r5⟩ := band_true r4
    obtain ⟨d6, r6⟩ := band_true r5
    obtain ⟨d7, r7⟩ := band_true r6
    obtain ⟨d8, d9⟩ := band_true r7
    have hda : Dart t (xA X) := d1
    have hdj : Dart t (xB X) := d2
    have hdk : Dart t (cD X) := d3
    have ej : xB X / 24 = xA X / 24 := Nat.eq_of_beq_eq_true d4
    have ek : cD X / 24 = xA X / 24 := Nat.eq_of_beq_eq_true d5
    have he1 : cE1 X < mo := Nat.le_of_ble_eq_true d6
    have he2 : cE2 X < mo := Nat.le_of_ble_eq_true d7
    have hp1 : 1 ≤ prem (ent L (cE1 X)) (xA X / 24) (hd (xA X)) (hd (xB X)) := Nat.le_of_ble_eq_true d8
    have hp2 : 1 ≤ prem (ent L (cE2 X)) (xA X / 24) (hd (xA X)) (hd (cD X)) := Nat.le_of_ble_eq_true d9
    refine verdict_ok (fun hok _ => ?_)
    obtain ⟨hv, hu⟩ := hwf _ hda
    have hj := (hwf _ hdj).2
    have hk := (hwf _ hdk).2
    -- the three edges
    have eu := hS.edge _ hda
    have ej' := hS.edge _ hdj
    have ek' := hS.edge _ hdk
    rw [gg_gmat hx hv] at eu
    rw [ej, gg_gmat hx hv] at ej'
    rw [ek, gg_gmat hx hv] at ek'
    obtain ⟨n1, n2, n3⟩ := neighbor_rel (hx _ hv) (hx _ hu) (hx _ hj) (hx _ hk) (sgnR_sq _) (sgnR_sq _)
      (sgnR_sq _) eu ej' ek'
    -- the signs of the two determinants
    have D1 := der_sign hR
      (prem4_sound (s := prem (ent L (cE1 X)) (xA X / 24) (hd (xA X)) (hd (xB X))) rfl hp1 (hL _ he1))
    have D2 := der_sign hR
      (prem4_sound (s := prem (ent L (cE2 X)) (xA X / 24) (hd (xA X)) (hd (cD X))) rfl hp2 (hL _ he2))
    have hs := sign_prod (xB X + cD X) hp1 hp2 D1 D2
    refine ⟨hj, hk, ?_⟩
    rw [gg_gmat hx hj]
    have bUJ := gb _ _ hu hj
    have bUK := gb _ _ hu hk
    have bJK := gb _ _ hj hk
    have sX := signed_enc (hI' _ _ hu hj) bUJ.2 (evenB (xA X + xB X))
    have sY := signed_enc (hI' _ _ hu hk) bUK.2 (evenB (xA X + cD X))
    rw [sg_even, sgnR_add] at sX sY
    have α2 := sgnR_sq (xA X)
    have eprod : sgnR (xA X) * sgnR (xB X) * det3 (x (xA X / 24)) (x (hd (xA X))) (x (hd (xB X)))
        * (sgnR (xA X) * sgnR (cD X) * det3 (x (xA X / 24)) (x (hd (xA X))) (x (hd (cD X))))
        = sgnR (xB X + cD X) * (det3 (x (xA X / 24)) (x (hd (xA X))) (x (hd (xB X)))
          * det3 (x (xA X / 24)) (x (hd (xA X))) (x (hd (cD X)))) := by
      rw [sgnR_add]
      linear_combination (sgnR (xB X) * sgnR (cD X) * det3 (x (xA X / 24)) (x (hd (xA X))) (x (hd (xB X)))
        * det3 (x (xA X / 24)) (x (hd (xA X))) (x (hd (cD X)))) * α2
    refine nbB_sound hok (cR_lt _ _) (cR_lt _ _) (cR_lt _ _) (cR_lt _ _) (cR_lt _ _) (cR_lt _ _) (cR_lt _ _)
      (cR_lt _ _) (cR_lt _ _) (cR_lt _ _) hc0 hc1 h1 h2 sX sY n1 n2 ?_ ?_ bJK.1 bJK.2
      (hI' _ _ hj hk)
    · rw [sg_even, show Nat.add (xB X) (cD X) = xB X + cD X from rfl, sgnR_add, eprod, sgnR_add]
      linear_combination n3
    · rw [eprod]
      exact hs.le

/-- Kind 15, subkind 3: the third coordinate of a vertex from the norm. -/
theorem tauStep_ok {L mo : Nat} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hR : Realizes true t x)
    (hL : ∀ k, k < mo → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (hI : SInv t (gmat x) S) (X : Nat) :
    StepOk t (gmat x) (xC (Nat.land X M180)) (tauStep L mo t X S) := by
  have hI' : ∀ p q, p < nv t → q < nv t → Enc (slot S p q) (dot3 (x p) (x q)) := by
    intro p q hp hq
    have := hI p q hp hq
    rwa [gg_gmat hx hp] at this
  unfold tauStep
  cases hpre : band (Nat.ble (Nat.add (cU X) 1) (nv t)) (band (Nat.ble (Nat.add (cV X) 1) (nv t))
      (band (Nat.ble (Nat.add (cW X) 1) (nv t)) (band (Nat.ble (Nat.add (cI X) 1) (nv t))
        (band
          (frameB (slot S (cU X) (cV X)) (slot S (cU X) (cW X)) (slot S (cV X) (cW X)) (cR X 0) (cR X 1)
            (cR X 2))
          (band (Nat.ble (Nat.add (cE1 X) 1) mo) (band (Nat.ble (Nat.add (cE2 X) 1) mo)
            (band (Nat.ble 1 (prem (ent L (cE1 X)) (cU X) (cV X) (cW X)))
              (Nat.ble 1 (prem (ent L (cE2 X)) (cU X) (cV X) (cI X)))))))))) with
  | false => exact stepOk_zero
  | true =>
    obtain ⟨a1, r1⟩ := band_true hpre
    obtain ⟨a2, r2⟩ := band_true r1
    obtain ⟨a3, r3⟩ := band_true r2
    obtain ⟨a4, r4⟩ := band_true r3
    obtain ⟨hfr, r5⟩ := band_true r4
    obtain ⟨d6, r6⟩ := band_true r5
    obtain ⟨d7, r7⟩ := band_true r6
    obtain ⟨d8, d9⟩ := band_true r7
    have hu : cU X < nv t := Nat.le_of_ble_eq_true a1
    have hv : cV X < nv t := Nat.le_of_ble_eq_true a2
    have hw : cW X < nv t := Nat.le_of_ble_eq_true a3
    have hi : cI X < nv t := Nat.le_of_ble_eq_true a4
    have he1 : cE1 X < mo := Nat.le_of_ble_eq_true d6
    have he2 : cE2 X < mo := Nat.le_of_ble_eq_true d7
    have hp1 : 1 ≤ prem (ent L (cE1 X)) (cU X) (cV X) (cW X) := Nat.le_of_ble_eq_true d8
    have hp2 : 1 ≤ prem (ent L (cE2 X)) (cU X) (cV X) (cI X) := Nat.le_of_ble_eq_true d9
    have hU := hx _ hu
    have hV := hx _ hv
    have hW := hx _ hw
    have hA := hx _ hi
    have hgram : 0 ≤ 1 + 2 * dot3 (x (cU X)) (x (cV X)) * dot3 (x (cU X)) (x (cW X)) * dot3 (x (cV X)) (x (cW X))
        - dot3 (x (cU X)) (x (cV X)) ^ 2 - dot3 (x (cU X)) (x (cW X)) ^ 2 - dot3 (x (cV X)) (x (cW X)) ^ 2 := by
      have := gram3_nonneg (x (cU X)) (x (cV X)) (x (cW X))
      rw [hU, hV, hW] at this
      linarith
    obtain ⟨κ, η, θ, hκ, hκ2, hη, hθ, hθ2, eq, eh, eH⟩ := frameB_sound hfr (slot_lt _ _ _) (slot_lt _ _ _)
      (cR_lt _ _) (cR_lt _ _) (cR_lt _ _) (hI' _ _ hu hv) (hI' _ _ hu hw) (hI' _ _ hv hw) hgram
    obtain ⟨σ, τ, hσ, hτ, hdot⟩ := frame_coords hU hV hW hκ hκ2 hη hθ hθ2
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hθ0 : θ ≠ 0 := hθ.ne'
    have unit : ∀ B, dot3 B B = 1 → (-1 ≤ σ B ∧ σ B ≤ 1) ∧ (-1 ≤ τ B ∧ τ B ≤ 1) := by
      intro B hB
      have h := hdot B B
      rw [hB] at h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        nlinarith [mul_self_nonneg (dot3 B (x (cU X))), mul_self_nonneg (σ B), mul_self_nonneg (τ B),
          mul_self_nonneg (σ B - 1), mul_self_nonneg (σ B + 1), mul_self_nonneg (τ B - 1),
          mul_self_nonneg (τ B + 1)]
    refine verdict_ok (fun hok _ => ?_)
    obtain ⟨hsig, s1⟩ := band_true hok
    obtain ⟨hroot, hd⟩ := band_true s1
    have es := sigB_sound hsig (slot_lt _ _ _) (cR_lt _ _) (slot_lt _ _ _) (cR_lt _ _) (hI' _ _ hu hv) eq
      (hI' _ _ hi hu) (hI' _ _ hi hv) hκ (hσ _) (unit _ hA).1
    have hnorm := hdot (x (cI X)) (x (cI X))
    rw [hA] at hnorm
    obtain ⟨er, hr1⟩ := rootB_sound hroot (cR_lt _ _) (slot_lt _ _ _) (cR_lt _ _) (hI' _ _ hi hu) es hnorm.symm
    -- the sign of the third coordinate
    have D1 := der_sign hR
      (prem4_sound (s := prem (ent L (cE1 X)) (cU X) (cV X) (cW X)) rfl hp1 (hL _ he1))
    have D2 := der_sign hR
      (prem4_sound (s := prem (ent L (cE2 X)) (cU X) (cV X) (cI X)) rfl hp2 (hL _ he2))
    have hs : 0 < sg (evenB (Nat.add (prem (ent L (cE1 X)) (cU X) (cV X) (cW X))
        (prem (ent L (cE2 X)) (cU X) (cV X) (cI X))))
        * (sgnR 0 * (det3 (x (cU X)) (x (cV X)) (x (cW X)) * det3 (x (cU X)) (x (cV X)) (x (cI X)))) :=
      sign_prod 0 hp1 hp2 D1 D2
    have e0 : sgnR 0 = 1 := by unfold sgnR; norm_num
    rw [e0, one_mul, tau_det hU hV hκ2 hη (hσ (x (cI X))) (hτ (x (cI X)))] at hs
    have hpos : 0 < κ ^ 2 * θ := by positivity
    -- the signed range of the third coordinate
    have eT : Enc (Bool.rec (motive := fun _ => Nat) (negR (cR X 4)) (cR X 4)
        (evenB (Nat.add (prem (ent L (cE1 X)) (cU X) (cV X) (cW X))
          (prem (ent L (cE2 X)) (cU X) (cV X) (cI X))))) (τ (x (cI X))) := by
      cases hb : evenB (Nat.add (prem (ent L (cE1 X)) (cU X) (cV X) (cW X))
          (prem (ent L (cE2 X)) (cU X) (cV X) (cI X))) with
      | true =>
        rw [hb, sg_true, one_mul] at hs
        have hτpos : 0 < τ (x (cI X)) := by
          by_contra hn
          have := mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.mp hn)
          nlinarith
        rw [abs_of_pos hτpos] at er
        exact er
      | false =>
        rw [hb, sg_false] at hs
        have hτneg : τ (x (cI X)) < 0 := by
          by_contra hn
          have := mul_nonneg hpos.le (not_lt.mp hn)
          nlinarith
        rw [abs_of_neg hτneg] at er
        have := enc_negR er hr1
        rwa [neg_neg] at this
    have hT : (Bool.rec (motive := fun _ => Nat) (negR (cR X 4)) (cR X 4)
        (evenB (Nat.add (prem (ent L (cE1 X)) (cU X) (cV X) (cW X))
          (prem (ent L (cE2 X)) (cU X) (cV X) (cI X))))) < 2 ^ 104 := by
      cases evenB (Nat.add (prem (ent L (cE1 X)) (cU X) (cV X) (cW X))
          (prem (ent L (cE2 X)) (cU X) (cV X) (cI X)))
      · exact negR_lt _
      · exact cR_lt _ _
    -- the coordinates of the third vertex of the frame
    have sW : σ (x (cW X)) = η := by
      have h := hσ (x (cW X))
      rw [dot3_comm (x (cW X)) (x (cV X)), dot3_comm (x (cW X)) (x (cU X))] at h
      exact mul_right_cancel₀ hκ0 (by rw [h, hη])
    have tW : τ (x (cW X)) = θ := by
      have h := hτ (x (cW X))
      rw [sW, hW, dot3_comm (x (cW X)) (x (cU X))] at h
      exact mul_right_cancel₀ hθ0 (by rw [h]; linear_combination -hθ2)
    refine ⟨hi, hw, ?_⟩
    rw [gg_gmat hx hi]
    refine dotB_sound hd (slot_lt _ _ _) (cR_lt _ _) hT (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _)
      (hI' _ _ hi hw) (hI' _ _ hi hu) es eT (hI' _ _ hu hw) eh eH ?_
    have h := hdot (x (cI X)) (x (cW X))
    rw [sW, tW, dot3_comm (x (cW X)) (x (cU X))] at h
    exact h

/-- Kind 15, subkind 4: the third coordinate of a vertex from the norm, with the sign of its range. -/
theorem tau2Step_ok (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hI : SInv t (gmat x) S) (X : Nat) :
    StepOk t (gmat x) (xC (Nat.land X M180)) (tau2Step t X S) := by
  have hD := DR_pos
  have hI' : ∀ p q, p < nv t → q < nv t → Enc (slot S p q) (dot3 (x p) (x q)) := by
    intro p q hp hq
    have := hI p q hp hq
    rwa [gg_gmat hx hp] at this
  unfold tau2Step
  cases hpre : coordPre t X S with
  | false => exact stepOk_zero
  | true =>
    obtain ⟨a1, r1⟩ := band_true hpre
    obtain ⟨a2, r2⟩ := band_true r1
    obtain ⟨a3, r3⟩ := band_true r2
    obtain ⟨a4, r4⟩ := band_true r3
    obtain ⟨hfr, hvi⟩ := band_true r4
    have hu : cU X < nv t := Nat.le_of_ble_eq_true a1
    have hv : cV X < nv t := Nat.le_of_ble_eq_true a2
    have hw : cW X < nv t := Nat.le_of_ble_eq_true a3
    have hi : cI X < nv t := Nat.le_of_ble_eq_true a4
    have hU := hx _ hu
    have hV := hx _ hv
    have hW := hx _ hw
    have hA := hx _ hi
    have hgram : 0 ≤ 1 + 2 * dot3 (x (cU X)) (x (cV X)) * dot3 (x (cU X)) (x (cW X)) * dot3 (x (cV X)) (x (cW X))
        - dot3 (x (cU X)) (x (cV X)) ^ 2 - dot3 (x (cU X)) (x (cW X)) ^ 2 - dot3 (x (cV X)) (x (cW X)) ^ 2 := by
      have := gram3_nonneg (x (cU X)) (x (cV X)) (x (cW X))
      rw [hU, hV, hW] at this
      linarith
    obtain ⟨κ, η, θ, hκ, hκ2, hη, hθ, hθ2, eq, eh, eH⟩ := frameB_sound hfr (slot_lt _ _ _) (slot_lt _ _ _)
      (cR_lt _ _) (cR_lt _ _) (cR_lt _ _) (hI' _ _ hu hv) (hI' _ _ hu hw) (hI' _ _ hv hw) hgram
    obtain ⟨σ, τ, hσ, hτ, hdot⟩ := frame_coords hU hV hW hκ hκ2 hη hθ hθ2
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hθ0 : θ ≠ 0 := hθ.ne'
    have unit : ∀ B, dot3 B B = 1 → (-1 ≤ σ B ∧ σ B ≤ 1) ∧ (-1 ≤ τ B ∧ τ B ≤ 1) := by
      intro B hB
      have h := hdot B B
      rw [hB] at h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        nlinarith [mul_self_nonneg (dot3 B (x (cU X))), mul_self_nonneg (σ B), mul_self_nonneg (τ B),
          mul_self_nonneg (σ B - 1), mul_self_nonneg (σ B + 1), mul_self_nonneg (τ B - 1),
          mul_self_nonneg (τ B + 1)]
    obtain ⟨esi, eti⟩ := vertB_sound hvi (slot_lt _ _ _) (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (cR_lt _ _)
      (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _) (hI' _ _ hu hv) (hI' _ _ hu hw) eq eh eH (hI' _ _ hi hu)
      (hI' _ _ hi hv) (hI' _ _ hi hw) hκ hθ (hσ _) (hτ _) (unit _ hA).1 (unit _ hA).2
    refine verdict_ok (fun hok _ => ?_)
    obtain ⟨hsign, s1⟩ := band_true hok
    obtain ⟨hroot, hd⟩ := band_true s1
    have hnorm := hdot (x (cI X)) (x (cI X))
    rw [hA] at hnorm
    obtain ⟨er, hr1⟩ := rootB_sound hroot (cR_lt _ _) (slot_lt _ _ _) (cR_lt _ _) (hI' _ _ hi hu) esi hnorm.symm
    -- the signed range of the third coordinate
    have eT : Enc (Bool.rec (motive := fun _ => Nat) (negR (cR X 5)) (cR X 5) (Nat.ble B1 (rLo (cR X 4))))
        (τ (x (cI X))) := by
      cases hb : Nat.ble B1 (rLo (cR X 4)) with
      | true =>
        have hl : ((B1 : Nat) : ℝ) ≤ (rLo (cR X 4) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hb
        rw [B1_cast] at hl
        have hτ0 : 0 ≤ τ (x (cI X)) := by
          have := eti.1
          by_contra hn
          have := mul_neg_of_pos_of_neg hD (not_le.mp hn)
          linarith
        rw [abs_of_nonneg hτ0] at er
        exact er
      | false =>
        rw [hb] at hsign
        have hb2 : Nat.ble (rHi (cR X 4)) B1 = true := by
          rcases bor_true hsign with h1 | h2
          · exact Bool.noConfusion h1
          · exact h2
        have hl : (rHi (cR X 4) : ℝ) ≤ ((B1 : Nat) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hb2
        rw [B1_cast] at hl
        have hτ0 : τ (x (cI X)) ≤ 0 := by
          have := eti.2
          by_contra hn
          have := mul_pos hD (not_le.mp hn)
          linarith
        rw [abs_of_nonpos hτ0] at er
        have := enc_negR er hr1
        rwa [neg_neg] at this
    have hT : (Bool.rec (motive := fun _ => Nat) (negR (cR X 5)) (cR X 5) (Nat.ble B1 (rLo (cR X 4)))) < 2 ^ 104 := by
      cases Nat.ble B1 (rLo (cR X 4))
      · exact negR_lt _
      · exact cR_lt _ _
    have sW : σ (x (cW X)) = η := by
      have h := hσ (x (cW X))
      rw [dot3_comm (x (cW X)) (x (cV X)), dot3_comm (x (cW X)) (x (cU X))] at h
      exact mul_right_cancel₀ hκ0 (by rw [h, hη])
    have tW : τ (x (cW X)) = θ := by
      have h := hτ (x (cW X))
      rw [sW, hW, dot3_comm (x (cW X)) (x (cU X))] at h
      exact mul_right_cancel₀ hθ0 (by rw [h]; linear_combination -hθ2)
    refine ⟨hi, hw, ?_⟩
    rw [gg_gmat hx hi]
    refine dotB_sound hd (slot_lt _ _ _) (cR_lt _ _) hT (slot_lt _ _ _) (cR_lt _ _) (cR_lt _ _)
      (hI' _ _ hi hw) (hI' _ _ hi hu) esi eT (hI' _ _ hu hw) eh eH ?_
    have h := hdot (x (cI X)) (x (cW X))
    rw [sW, tW, dot3_comm (x (cW X)) (x (cU X))] at h
    exact h

/-- The ends of the darts of a negative quadrilateral at its fourth vertex. -/
theorem nq_arith (tt a s : Nat) (hs : s < 2) :
    (24 * tt + 2 * hd a + s) / 24 = tt ∧ hd (24 * tt + 2 * hd a + s) = hd a ∧
      (24 * tt + 2 * hd a + s) % 2 = s := by
  have e : hd a = a % 24 / 2 := rfl
  have e' : hd (24 * tt + 2 * hd a + s) = (24 * tt + 2 * hd a + s) % 24 / 2 := rfl
  rw [e']
  omega

/-- Kind 15, subkind 1: a negative quadrilateral. -/
theorem nqStep_ok {P : GPar} {c : ℝ} {clo chi : Nat} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1)
    (hS : GramSat P t c (gmat x)) (hI : SInv t (gmat x) S) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t)
    (X : Nat) : StepOk t (gmat x) (xC (Nat.land X M180)) (nqStep t clo chi X S) := by
  have hI' : ∀ p q, p < nv t → q < nv t → Enc (slot S p q) (dot3 (x p) (x q)) := by
    intro p q hp hq
    have := hI p q hp hq
    rwa [gg_gmat hx hp] at this
  have gb : ∀ p q, p < nv t → q < nv t → dot3 (x p) (x q) ^ 2 ≤ 1 := by
    intro p q hp hq
    have := gg_one hS hc1 hp hq
    rw [gg_gmat hx hp] at this
    nlinarith only [this.1, this.2]
  unfold nqStep
  cases hpre : band (dartB t (xA X)) (band (dartB t (xB X)) (band (Nat.beq (Nat.div (xB X) 24) (Nat.div (xA X) 24))
      (band
        (dartB t (Nat.add (Nat.add (Nat.mul 24 (xT X)) (Nat.mul 2 (hd (xA X)))) (Nat.mod (Nat.add (xA X) (xF X)) 2)))
        (band
          (dartB t (Nat.add (Nat.add (Nat.mul 24 (xT X)) (Nat.mul 2 (hd (xB X))))
            (Nat.mod (Nat.add (Nat.add (xB X) (xF X)) 1) 2)))
          (nqCore clo chi (slot S (hd (xA X)) (hd (xB X))) (slot S (Nat.div (xA X) 24) (xT X))))))) with
  | false => exact stepOk_zero
  | true =>
    exfalso
    obtain ⟨d1, r1⟩ := band_true hpre
    obtain ⟨d2, r2⟩ := band_true r1
    obtain ⟨d3, r3⟩ := band_true r2
    obtain ⟨d4, r4⟩ := band_true r3
    obtain ⟨d5, d6⟩ := band_true r4
    have hda : Dart t (xA X) := d1
    have hdb : Dart t (xB X) := d2
    have eb : xB X / 24 = xA X / 24 := Nat.eq_of_beq_eq_true d3
    have hta : Dart t (24 * xT X + 2 * hd (xA X) + (xA X + xF X) % 2) := d4
    have htb : Dart t (24 * xT X + 2 * hd (xB X) + (xB X + xF X + 1) % 2) := d5
    obtain ⟨hv, hu⟩ := hwf _ hda
    have hw := (hwf _ hdb).2
    obtain ⟨qa1, qa2, qa3⟩ := nq_arith (xT X) (xA X) ((xA X + xF X) % 2) (Nat.mod_lt _ (by decide))
    obtain ⟨qb1, qb2, qb3⟩ := nq_arith (xT X) (xB X) ((xB X + xF X + 1) % 2) (Nat.mod_lt _ (by decide))
    have htt : xT X < nv t := by
      have := (hwf _ hta).1
      rwa [qa1] at this
    -- the four edges
    have e1 := hS.edge _ hda
    have e2 := hS.edge _ hdb
    have e3 := hS.edge _ hta
    have e4 := hS.edge _ htb
    rw [gg_gmat hx hv] at e1
    rw [eb, gg_gmat hx hv] at e2
    rw [qa1, qa2, gg_gmat hx htt, sgnR_congr (n := xA X + xF X) (by rw [qa3]), sgnR_add] at e3
    rw [qb1, qb2, gg_gmat hx htt, sgnR_congr (n := xB X + xF X + 1) (by rw [qb3]),
      sgnR_add, sgnR_add] at e4
    have s1 : sgnR 1 = -1 := by unfold sgnR; norm_num
    have e4' : dot3 (x (xT X)) (x (hd (xB X))) = -(sgnR (xB X) * sgnR (xF X)) * c := by
      rw [e4, s1]; ring
    have rel := negquad_rel (hx _ hu) (hx _ hv) (hx _ hw) (hx _ htt) (sgnR_sq _) (sgnR_sq _) (sgnR_sq _)
      e1 e2 e3 e4'
    exact nqCore_false d6 (slot_lt _ _ _) (slot_lt _ _ _) hc0 hc1 h1 h2 (hI' _ _ hu hw) (hI' _ _ hv htt)
      (gb _ _ hu hw) (gb _ _ hv htt) rel

/-- A coordinate instruction either preserves the Gram enclosure, proves a
contradiction, or rejects the proposed instruction. -/
theorem coordStep_ok {ori : Bool} {P : GPar} {c : ℝ} {clo chi L mo : Nat}
    (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hO : OriOk ori L mo t x)
    (hS : GramSat P t c (gmat x)) (hI : SInv t (gmat x) S) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi)
    (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) (X : Nat) :
    StepOk t (gmat x) (xC (Nat.land X M180)) (coordStep ori L mo t clo chi X S) := by
  unfold coordStep
  split
  · exact frameStep_ok hx hI X
  split
  · split
    · rename_i ho
      obtain ⟨hR,hL⟩ := hO ho
      exact nbStep_ok hx hR hL hS hI hc0 hc1 h1 h2 hwf X
    · exact stepOk_zero
  split
  · exact nqStep_ok hx hS hI hc0 hc1 h1 h2 hwf X
  split
  · split
    · rename_i ho
      obtain ⟨hR,hL⟩ := hO ho
      exact tauStep_ok hx hR hL hI X
    · exact stepOk_zero
  split
  · exact tau2Step_ok hx hI X
  · exact stepOk_zero

end Coord

/-! ## Derivations, leaves and hints -/

section Leaves

variable {ori : Bool} {L mo : Nat} {P : GPar} {t : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ} {clo chi S : Nat}

/-- The test of an entry of a derivation with long entries. -/
theorem vstep_ok (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hO : OriOk ori L mo t x)
    (hS : GramSat P t c (gmat x)) (hI : SInv t (gmat x) S) (hc1 : c ≤ 1)
    (h35 : 3 * DN ≤ 5 * clo) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hchi : 4 * chi ≤ 3 * DN)
    (hle : clo ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)}
    (hF : ∀ f ∈ fs, Face t f) (X : Nat) :
    StepOk t (gmat x) (xC (Nat.land X M180))
      (vstep ori L mo t (cornersAll fs) clo chi X S) := by
  have hc0 : 0 ≤ c := by
    by_contra hn
    have := mul_neg_of_pos_of_neg DR_pos (not_le.mp hn)
    linarith only [this, h1, (Nat.cast_nonneg clo : (0 : ℝ) ≤ clo)]
  unfold vstep
  cases h13 : Nat.ble 13 (Nat.land X 15) with
  | true => exact coordStep_ok hx hO hS hI hc0 hc1 h1 h2 hwf X
  | false => exact gstep_ok hS hI hc1 h35 h1 h2 hchi hle hwf hF (Nat.land X M180)

/-- An accepted derivation from a state enclosing a realization would yield a contradiction. -/
theorem vfold_sound (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hO : OriOk ori L mo t x)
    (hS : GramSat P t c (gmat x)) (hnv : nv t ≤ 12) (hc1 : c ≤ 1)
    (h35 : 3 * DN ≤ 5 * clo) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hchi : 4 * chi ≤ 3 * DN)
    (hle : clo ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)}
    (hF : ∀ f ∈ fs, Face t f) :
    ∀ (m X S : Nat), SInv t (gmat x) S → vfold ori L mo t (cornersAll fs) clo chi m X S = true →
      False := by
  intro m
  induction m with
  | zero => intro X S _ h; cases h
  | succ m ih =>
    intro X S hI h
    have hr := vstep_ok hx hO hS hI hc1 h35 h1 h2 hchi hle hwf hF X
    have h' : (Bool.rec (motive := fun _ => Bool)
        (Nat.beq (vstep ori L mo t (cornersAll fs) clo chi X S) 1)
        (vfold ori L mo t (cornersAll fs) clo chi m
          (Nat.shiftRight X (Bool.rec (motive := fun _ => Nat) 180 1324 (Nat.ble 13 (Nat.land X 15))))
          (upd2 S (Nat.sub (vstep ori L mo t (cornersAll fs) clo chi X S) 2) (xC (Nat.land X M180))))
        (Nat.ble 2 (vstep ori L mo t (cornersAll fs) clo chi X S))) = true := h
    generalize vstep ori L mo t (cornersAll fs) clo chi X S = r at hr h'
    cases h2r : Nat.ble 2 r with
    | false =>
      rw [h2r] at h'
      exact hr.1 (Nat.eq_of_beq_eq_true h')
    | true =>
      rw [h2r] at h'
      have h2' : 2 ≤ r := Nat.le_of_ble_eq_true h2r
      obtain ⟨p, q, hs, hp, hq, henc⟩ := hr.2 (r - 2) (by omega)
      have hI' : SInv t (gmat x) (upd2 S (Nat.sub r 2) (xC (Nat.land X M180))) := by
        have e : Nat.sub r 2 = 16 * p + q := hs
        rw [e]
        exact sinv_upd hnv hI hp hq (xC_lt _) henc
      exact ih _ _ hI' h'

/-- A fold over accepted claims whose last state passes a test: a state that satisfies the invariant and
passes the test. -/
theorem vfin_sound {fin : Nat → Nat → Bool} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1)
    (hO : OriOk true L mo t x) (hS : GramSat P t c (gmat x)) (hnv : nv t ≤ 12) (hc1 : c ≤ 1)
    (h35 : 3 * DN ≤ 5 * clo) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hchi : 4 * chi ≤ 3 * DN)
    (hle : clo ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)}
    (hF : ∀ f ∈ fs, Face t f) :
    ∀ (m X S : Nat), SInv t (gmat x) S → vfin fin L mo t (cornersAll fs) clo chi m X S = true →
      ∃ X' S', SInv t (gmat x) S' ∧ fin S' X' = true := by
  intro m
  induction m with
  | zero =>
    intro X S hI h
    exact ⟨X, S, hI, h⟩
  | succ m ih =>
    intro X S hI h
    have hr := vstep_ok hx hO hS hI hc1 h35 h1 h2 hchi hle hwf hF X
    have h' : (Bool.rec (motive := fun _ => Bool) false
        (vfin fin L mo t (cornersAll fs) clo chi m
          (Nat.shiftRight X (Bool.rec (motive := fun _ => Nat) 180 1324 (Nat.ble 13 (Nat.land X 15))))
          (upd2 S (Nat.sub (vstep true L mo t (cornersAll fs) clo chi X S) 2) (xC (Nat.land X M180))))
        (Nat.ble 2 (vstep true L mo t (cornersAll fs) clo chi X S))) = true := h
    generalize vstep true L mo t (cornersAll fs) clo chi X S = r at hr h'
    cases h2r : Nat.ble 2 r with
    | false =>
      rw [h2r] at h'
      exact Bool.noConfusion h'
    | true =>
      rw [h2r] at h'
      have h2' : 2 ≤ r := Nat.le_of_ble_eq_true h2r
      obtain ⟨p, q, hs, hp, hq, henc⟩ := hr.2 (r - 2) (by omega)
      have hI' : SInv t (gmat x) (upd2 S (Nat.sub r 2) (xC (Nat.land X M180))) := by
        have e : Nat.sub r 2 = 16 * p + q := hs
        rw [e]
        exact sinv_upd hnv hI hp hq (xC_lt _) henc
      exact ih _ _ hI' h'

/-- A leaf that the test accepts and that contains `c`. -/
theorem vleafB_sound (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hO : OriOk ori L mo t x)
    (hS : GramSat P t c (gmat x)) (hnv : nv t ≤ 12)
    (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f)
    {clo chi X m : Nat} (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi)
    (h : vleafB ori L mo t (cornersAll fs) clo chi X m = true) : False := by
  have hD0 := DR_pos
  obtain ⟨h35, h234⟩ := band_true h
  obtain ⟨hle, h34⟩ := band_true h234
  obtain ⟨hchi, hfold⟩ := band_true h34
  have h35' : 3 * DN ≤ 5 * clo := Nat.le_of_ble_eq_true h35
  have hle' : clo ≤ chi := Nat.le_of_ble_eq_true hle
  have hchi' : 4 * chi ≤ 3 * DN := Nat.le_of_ble_eq_true hchi
  have a34 : ((4 * chi : Nat) : ℝ) ≤ ((3 * DN : Nat) : ℝ) := by exact_mod_cast hchi'
  push_cast at a34
  rw [DN_cast] at a34
  have hc1 : c ≤ 1 := by
    by_contra hn
    have := mul_lt_mul_of_pos_left (not_le.mp hn) hD0
    linarith
  exact vfold_sound hx hO hS hnv hc1 h35' h1 h2 hchi' hle' hwf hF m X _ (ginit_inv hS hnv h2 hchi') hfold

/-- The leaves reach beyond `c` only through a leaf that contains `c`. -/
theorem vleaves_sound (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hO : OriOk ori L mo t x)
    (hS : GramSat P t c (gmat x)) (hnv : nv t ≤ 12)
    (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f) :
    ∀ (nl X reach : Nat), (reach : ℝ) ≤ DR * c →
      ∀ R, vleavesGo ori L mo t (cornersAll fs) (nl + 1) X reach = R + 1 →
        (R : ℝ) < DR * c := by
  intro nl
  induction nl with
  | zero =>
    intro X reach hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0 (Nat.add (fld X 56 56) 1)
        (band (Nat.ble (fld X 0 56) reach)
          (vleafB ori L mo t (cornersAll fs) (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 146)
            (fld X 112 10)))) = R + 1 := hR
    cases hc : band (Nat.ble (fld X 0 56) reach)
        (vleafB ori L mo t (cornersAll fs) (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 146)
          (fld X 112 10)) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      obtain ⟨hle, hleaf⟩ := band_true hc
      have hlo : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c :=
        le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hle) hr
      have hRe : R = fld X 56 56 := by
        have : fld X 56 56 + 1 = R + 1 := hR'
        omega
      rw [hRe]
      by_cases hin : DR * c ≤ ((fld X 56 56 : Nat) : ℝ)
      · exact (vleafB_sound hx hO hS hnv hwf hF hlo hin hleaf).elim
      · exact not_le.mp hin
  | succ nl ih =>
    intro X reach hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0
        (vleavesGo ori L mo t (cornersAll fs) (nl + 1) (Nat.shiftRight X (Nat.add 146 (fld X 122 24)))
          (fld X 56 56))
        (band (Nat.ble (fld X 0 56) reach)
          (vleafB ori L mo t (cornersAll fs) (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 146)
            (fld X 112 10)))) = R + 1 := hR
    cases hc : band (Nat.ble (fld X 0 56) reach)
        (vleafB ori L mo t (cornersAll fs) (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 146)
          (fld X 112 10)) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      obtain ⟨hle, hleaf⟩ := band_true hc
      have hlo : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c :=
        le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hle) hr
      by_cases hin : DR * c ≤ ((fld X 56 56 : Nat) : ℝ)
      · exact (vleafB_sound hx hO hS hnv hwf hF hlo hin hleaf).elim
      · exact ih _ _ (le_of_lt (not_le.mp hin)) R hR'

/-- An accepted hint excludes all unit vectors satisfying its asserted Gram and orientation conditions. -/
theorem gramXB_sound {h : Nat} (hb : gramXB ori L mo P t h = true)
    (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hO : OriOk ori L mo t x)
    (hS : GramSat P t c (gmat x)) : False := by
  have hD0 := DR_pos
  have hb0 : gramXGo ori L mo P t (facesOf8 (fld h 0 6) (fld h 14 (Nat.mul 84 (fld h 0 6)))) (fld h 6 8)
    (Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6)))) = true := hb
  generalize facesOf8 (fld h 0 6) (fld h 14 (Nat.mul 84 (fld h 0 6))) = fs at hb0
  generalize Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6))) = X at hb0
  generalize fld h 6 8 = nl at hb0
  obtain ⟨hfaces, h234567⟩ := band_true hb0
  obtain ⟨hwfB, h34567⟩ := band_true h234567
  obtain ⟨hn, h4567⟩ := band_true h34567
  obtain ⟨h3, h567⟩ := band_true h4567
  obtain ⟨h4, h67⟩ := band_true h567
  obtain ⟨h5, h6⟩ := band_true h67
  have hF : ∀ f ∈ fs, Face t f := fun f hf => faceB_true (allL_true hfaces f hf)
  obtain ⟨hnv, hwf⟩ := wfB_true hwfB
  have hloD : (1 : ℝ) ≤ P.loD := by exact_mod_cast Nat.le_of_ble_eq_true h3
  have hhiD : (1 : ℝ) ≤ P.hiD := by exact_mod_cast Nat.le_of_ble_eq_true h4
  -- the first leaf begins at most at `c`
  have h5n : fld X 0 56 * P.loD ≤ P.loN * DN := Nat.le_of_ble_eq_true h5
  have h5' : ((fld X 0 56 * P.loD : Nat) : ℝ) ≤ ((P.loN * DN : Nat) : ℝ) := by exact_mod_cast h5n
  have hstart : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c := by
    have lo := hS.lo
    push_cast at h5'
    rw [DN_cast] at h5'
    have : ((fld X 0 56 : Nat) : ℝ) * P.loD ≤ DR * c * P.loD := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  -- the leaves end beyond `c`
  obtain ⟨n, rfl⟩ : ∃ n, nl = n + 1 := ⟨nl - 1, by have := Nat.le_of_ble_eq_true hn; omega⟩
  have h6n : P.hiN * DN + P.hiD ≤ vleavesGo ori L mo t (cornersAll fs) (n + 1) X (fld X 0 56) * P.hiD :=
    Nat.le_of_ble_eq_true h6
  have hpos : 1 ≤ vleavesGo ori L mo t (cornersAll fs) (n + 1) X (fld X 0 56) := by
    by_contra hz
    have e0 : vleavesGo ori L mo t (cornersAll fs) (n + 1) X (fld X 0 56) = 0 := by omega
    rw [e0] at h6n
    have := Nat.le_of_ble_eq_true h4
    omega
  obtain ⟨R, hR⟩ : ∃ R, vleavesGo ori L mo t (cornersAll fs) (n + 1) X (fld X 0 56) = R + 1 :=
    ⟨vleavesGo ori L mo t (cornersAll fs) (n + 1) X (fld X 0 56) - 1, by omega⟩
  have hlt := vleaves_sound hx hO hS hnv hwf hF n X (fld X 0 56) hstart R hR
  rw [hR] at h6n
  have h6'' : ((P.hiN * DN + P.hiD : Nat) : ℝ) ≤ (((R + 1) * P.hiD : Nat) : ℝ) := by exact_mod_cast h6n
  push_cast at h6''
  rw [DN_cast] at h6''
  have hi := hS.hi
  have : DR * c * P.hiD ≤ (R : ℝ) * P.hiD := by nlinarith
  have := le_of_mul_le_mul_right this (by linarith)
  linarith

/-- A hint with orientations that the test accepts. -/
private theorem gramOB_false {h : Nat} (hb : gramOB P t h = true) (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1)
    (hR : Realizes true t x) (hS : GramSat P t c (gmat x)) : False := by
  have hb0 : gramOGo P t (facesOf8 (fld h 0 6) (fld h 15 (Nat.mul 84 (fld h 0 6)))) (fld h 6 9)
    (fld h (Nat.add 15 (Nat.mul 84 (fld h 0 6))) (Nat.mul 72 (fld h 6 9)))
    (Nat.shiftRight h (Nat.add (Nat.add 15 (Nat.mul 84 (fld h 0 6))) (Nat.mul 72 (fld h 6 9)))) = true := hb
  generalize facesOf8 (fld h 0 6) (fld h 15 (Nat.mul 84 (fld h 0 6))) = ofs at hb0
  obtain ⟨hw, r⟩ := band_true hb0
  obtain ⟨he, hg⟩ := band_true r
  have hf : ∀ f ∈ ofs, WalkFrom t (lastN f) f := fun f hm =>
    walkB_true (show walkB t f (lastN f) = true from allL_true hw f hm)
  exact gramXB_sound hg hx (fun _ => ⟨hR, entries_sound hf he⟩) hS

end Leaves

/-! ## The theorems -/

/-- **Soundness of the test of the trees for inner products of vectors.** If the test accepts a hint for the
map `t`, then no unit vectors of `ℝ³` have inner products that satisfy the system of `t` with the range `P` of
the coherence. -/
theorem gramVB_sound {P : GPar} {t h : Nat} (hb : gramVB P t h = true) : GramVecInfeasible P t := by
  rintro ⟨c, x, hx, hS⟩
  exact gramXB_sound (ori := false) (L := 0) (mo := 0) hb hx (fun e => Bool.noConfusion e) hS

/-- **Soundness of the test with orientations.** If the test accepts a hint for the map `t`, then no unit
vectors of `ℝ³` have determinants with the signs that the map prescribes and inner products that satisfy the
system of `t` with the range `P` of the coherence. -/
theorem gramOB_sound {P : GPar} {t h : Nat} (hb : gramOB P t h = true) : GramOrientInfeasible P t := by
  rintro ⟨c, x, hx, hR, hS⟩
  exact gramOB_false hb hx hR hS

/-- The systems of the maps with the indices `is` of a table have no solutions by inner products of unit
vectors of `ℝ³`. -/
theorem gramVChunk_sound {P : GPar} {tab is hs : List Nat} (h : gramVChunk P tab is hs = true) :
    ∀ i ∈ is, GramVecInfeasible P (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramVB P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramVB_sound hh

/-- The systems of the maps with the indices `is` of a table have no solutions by inner products of unit
vectors of `ℝ³` whose determinants have the prescribed signs. -/
theorem gramOChunk_sound {P : GPar} {tab is hs : List Nat} (h : gramOChunk P tab is hs = true) :
    ∀ i ∈ is, GramOrientInfeasible P (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramOB P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramOB_sound hh

end LinePackings.Certificates.Map
