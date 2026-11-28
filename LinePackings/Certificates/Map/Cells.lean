module

public import LinePackings.Certificates.Map.GramPlaceKernel
public import LinePackings.Certificates.Map.GramRoomSound

/-!
# Cells of the charts of the sphere, and centred forms

The real numbers behind the test of `LinePackings.Certificates.Map.GramPlaceKernel`.

* `CenEnc s a x`: the centred form `a` encloses the number `x` at the scale `s`; `mul_cen` and `dot_cen` are
  the enclosures of a product and of an inner product.
* `chartV ax u v` is the vector with the coordinate one at the axis `ax` and the coordinates `u`, `v` at the
  other places, and `InCellAt C u v z` says that `z` is this vector for the axis of the cell `C` and that
  `u`, `v` lie in its rectangle. `zV_enc`, `nMax_ge`, `nMin_le`: the centred forms and the bounds of the norm
  that the test computes for a cell enclose those of its points.
* `coreRej_real`, `pairRej_real`: an accepted rejection is an inequality between an inner product and norms,
  for all points of the cells.
* `unit_core`, `unit_pair`: for unit vectors that are positive multiples of such points, the inequality is one
  between their inner product and the coherence.
* `chart_exists`: a unit vector, or its negative, is a positive multiple of a point of a whole chart.
-/

public section

namespace LinePackings.Certificates.Map

/-! ## Centred forms -/

/-- The centred form `a` encloses the number `x` at the scale `s`. -/
@[expose] def CenEnc (s : ℝ) (a : Cen) (x : ℝ) : Prop := |s * x - ((a.p : ℝ) - (a.n : ℝ))| ≤ (a.r : ℝ)

/-- The three centred forms of `v` enclose the coordinates of `z` at the scale `s`. -/
@[expose] def V3Enc (s : ℝ) (v : V3) (z : Fin 3 → ℝ) : Prop :=
  CenEnc s v.x (z 0) ∧ CenEnc s v.y (z 1) ∧ CenEnc s v.z (z 2)

theorem absD_cast (p n : Nat) : ((absD p n : Nat) : ℝ) = |(p : ℝ) - (n : ℝ)| := by
  show ((p - n + (n - p) : Nat) : ℝ) = _
  rcases Nat.le_total p n with h | h
  · have h' : (p : ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have h' : (n : ℝ) ≤ p := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

/-- A difference of natural numbers, as a real number, is at most `y` if the difference of the real numbers
is. -/
theorem natSub_le {a b : Nat} {y : ℝ} (h : (a : ℝ) - b ≤ y) (hy : 0 ≤ y) : ((Nat.sub a b : Nat) : ℝ) ≤ y := by
  show ((a - b : Nat) : ℝ) ≤ y
  rcases Nat.le_total b a with h' | h'
  · rw [Nat.cast_sub h']
    exact h
  · rw [Nat.sub_eq_zero_of_le h']
    simpa using hy

theorem natSub_nonneg (a b : Nat) : (0 : ℝ) ≤ ((Nat.sub a b : Nat) : ℝ) := Nat.cast_nonneg _

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  have hlt' : b < a := lt_of_not_ge hlt
  nlinarith

theorem lt_of_sq_lt {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hlt
  have hlt' : b ≤ a := le_of_not_gt hlt
  nlinarith

/-- The product of two numbers near `m` and `m'`. -/
theorem abs_mul_sub_le {A B m m' r r' : ℝ} (hA : |A - m| ≤ r) (hB : |B - m'| ≤ r') :
    |A * B - m * m'| ≤ |m| * r' + |m'| * r + r * r' := by
  have e : A * B - m * m' = m * (B - m') + m' * (A - m) + (A - m) * (B - m') := by ring
  have hr : 0 ≤ r := le_trans (abs_nonneg _) hA
  rw [e]
  calc |m * (B - m') + m' * (A - m) + (A - m) * (B - m')|
      ≤ |m * (B - m')| + |m' * (A - m)| + |(A - m) * (B - m')| := abs_add_three _ _ _
    _ = |m| * |B - m'| + |m'| * |A - m| + |A - m| * |B - m'| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ |m| * r' + |m'| * r + r * r' := by
        have h1 := mul_le_mul_of_nonneg_left hB (abs_nonneg m)
        have h2 := mul_le_mul_of_nonneg_left hA (abs_nonneg m')
        have h3 := mul_le_mul hA hB (abs_nonneg _) hr
        linarith

theorem mulPN_cast (a b : Cen) :
    ((mulP a b : Nat) : ℝ) - ((mulN a b : Nat) : ℝ) = ((a.p : ℝ) - a.n) * ((b.p : ℝ) - b.n) := by
  simp only [mulP, mulN, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

theorem mulR_cast (a b : Cen) :
    ((mulR a b : Nat) : ℝ) = |(a.p : ℝ) - a.n| * b.r + |(b.p : ℝ) - b.n| * a.r + (a.r : ℝ) * b.r := by
  simp only [mulR, Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [absD_cast, absD_cast]

/-- The centred form of a product. -/
theorem mul_cen {s s' : ℝ} {a b : Cen} {x y : ℝ} (ha : CenEnc s a x) (hb : CenEnc s' b y) :
    |s * s' * (x * y) - (((mulP a b : Nat) : ℝ) - ((mulN a b : Nat) : ℝ))| ≤ ((mulR a b : Nat) : ℝ) := by
  rw [mulPN_cast, mulR_cast]
  have e : s * s' * (x * y) = s * x * (s' * y) := by ring
  rw [e]
  exact abs_mul_sub_le ha hb

/-- The centred form of an inner product. -/
theorem dot_cen {s s' : ℝ} {a b : V3} {z w : Fin 3 → ℝ} (ha : V3Enc s a z) (hb : V3Enc s' b w) :
    |s * s' * dot3 z w - (((dotP a b : Nat) : ℝ) - ((dotN a b : Nat) : ℝ))| ≤ ((dotR a b : Nat) : ℝ) := by
  obtain ⟨a0, a1, a2⟩ := ha
  obtain ⟨b0, b1, b2⟩ := hb
  have h0 := mul_cen a0 b0
  have h1 := mul_cen a1 b1
  have h2 := mul_cen a2 b2
  have eP : ((dotP a b : Nat) : ℝ) = (mulP a.x b.x : Nat) + (mulP a.y b.y : Nat) + (mulP a.z b.z : Nat) := by
    simp only [dotP, Nat.add_eq]
    push_cast
    ring
  have eN : ((dotN a b : Nat) : ℝ) = (mulN a.x b.x : Nat) + (mulN a.y b.y : Nat) + (mulN a.z b.z : Nat) := by
    simp only [dotN, Nat.add_eq]
    push_cast
    ring
  have eR : ((dotR a b : Nat) : ℝ) = (mulR a.x b.x : Nat) + (mulR a.y b.y : Nat) + (mulR a.z b.z : Nat) := by
    simp only [dotR, Nat.add_eq]
    push_cast
    ring
  have e : s * s' * dot3 z w - (((dotP a b : Nat) : ℝ) - ((dotN a b : Nat) : ℝ))
      = (s * s' * (z 0 * w 0) - (((mulP a.x b.x : Nat) : ℝ) - ((mulN a.x b.x : Nat) : ℝ)))
        + (s * s' * (z 1 * w 1) - (((mulP a.y b.y : Nat) : ℝ) - ((mulN a.y b.y : Nat) : ℝ)))
        + (s * s' * (z 2 * w 2) - (((mulP a.z b.z : Nat) : ℝ) - ((mulN a.z b.z : Nat) : ℝ))) := by
    rw [eP, eN]
    unfold dot3
    ring
  rw [e, eR]
  have := abs_add_three (s * s' * (z 0 * w 0) - (((mulP a.x b.x : Nat) : ℝ) - ((mulN a.x b.x : Nat) : ℝ)))
    (s * s' * (z 1 * w 1) - (((mulP a.y b.y : Nat) : ℝ) - ((mulN a.y b.y : Nat) : ℝ)))
    (s * s' * (z 2 * w 2) - (((mulP a.z b.z : Nat) : ℝ) - ((mulN a.z b.z : Nat) : ℝ)))
  linarith

/-- The lower bound of the test for the absolute value of a number with a centred form. -/
theorem lowC_le {P N R : Nat} {y : ℝ} (h : |y - ((P : ℝ) - (N : ℝ))| ≤ (R : ℝ)) :
    ((lowC P N R : Nat) : ℝ) ≤ |y| := by
  refine natSub_le ?_ (abs_nonneg y)
  rw [absD_cast]
  have t := abs_sub_abs_le_abs_sub ((P : ℝ) - N) y
  have e : |(P : ℝ) - N - y| = |y - ((P : ℝ) - N)| := abs_sub_comm _ _
  rw [e] at t
  linarith

theorem sqN_cast (a : Nat) : ((sqN a : Nat) : ℝ) = (a : ℝ) ^ 2 := by
  show ((a * a : Nat) : ℝ) = _
  push_cast
  ring

/-! ## Cells -/

/-- The vector with the coordinate one at the axis `ax` and the coordinates `u`, `v` at the other places; the
axis is the third coordinate for `ax ≥ 2`. -/
@[expose] noncomputable def chartV (ax : Nat) (u v : ℝ) : Fin 3 → ℝ :=
  Nat.rec (motive := fun _ => Fin 3 → ℝ) ![1, u, v]
    (fun n _ => Nat.rec (motive := fun _ => Fin 3 → ℝ) ![u, 1, v] (fun _ _ => ![u, v, 1]) n) ax

/-- `z` is the point with the coordinates `u`, `v` of the cell `C`. -/
@[expose] def InCellAt (C : Cell) (u v : ℝ) (z : Fin 3 → ℝ) : Prop :=
  (C.ul : ℝ) ≤ DR * (u + 1) ∧ DR * (u + 1) ≤ (C.uh : ℝ) ∧ (C.vl : ℝ) ≤ DR * (v + 1) ∧ DR * (v + 1) ≤ (C.vh : ℝ) ∧
    z = chartV C.ax u v

theorem chart_norm (ax : Nat) (u v : ℝ) : dot3 (chartV ax u v) (chartV ax u v) = 1 + u ^ 2 + v ^ 2 := by
  rcases ax with _ | _ | ax
  · show dot3 ![1, u, v] ![1, u, v] = _
    unfold dot3
    simp
    ring
  · show dot3 ![u, 1, v] ![u, 1, v] = _
    unfold dot3
    simp
    ring
  · show dot3 ![u, v, 1] ![u, v, 1] = _
    unfold dot3
    simp
    ring

theorem cenU_enc {lo hi : Nat} {u : ℝ} (h1 : (lo : ℝ) ≤ DR * (u + 1)) (h2 : DR * (u + 1) ≤ (hi : ℝ)) :
    CenEnc (2 * DR) (cenU lo hi) u := by
  have hle : lo ≤ hi := by exact_mod_cast le_trans h1 h2
  show |2 * DR * u - (((Nat.add lo hi : Nat) : ℝ) - ((B1 : Nat) : ℝ))| ≤ ((Nat.sub hi lo : Nat) : ℝ)
  have e1 : ((Nat.add lo hi : Nat) : ℝ) = (lo : ℝ) + hi := by
    show ((lo + hi : Nat) : ℝ) = _
    push_cast
    ring
  have e2 : ((Nat.sub hi lo : Nat) : ℝ) = (hi : ℝ) - lo := by
    show ((hi - lo : Nat) : ℝ) = _
    rw [Nat.cast_sub hle]
  rw [B1_cast, e1, e2, abs_le]
  constructor <;> linarith

theorem cenOne_enc : CenEnc (2 * DR) cenOne 1 := by
  show |2 * DR * 1 - (((B1 : Nat) : ℝ) - ((0 : Nat) : ℝ))| ≤ ((0 : Nat) : ℝ)
  rw [B1_cast]
  simp

/-- The centred forms of the test enclose the coordinates of a point of the cell. -/
theorem zV_enc {C : Cell} {u v : ℝ} {z : Fin 3 → ℝ} (h : InCellAt C u v z) : V3Enc (2 * DR) (zV C) z := by
  obtain ⟨ax, ul, uh, vl, vh⟩ := C
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  have hu : CenEnc (2 * DR) (cenU ul uh) u := cenU_enc h1 h2
  have hv : CenEnc (2 * DR) (cenU vl vh) v := cenU_enc h3 h4
  rcases ax with _ | _ | ax
  · exact ⟨cenOne_enc, hu, hv⟩
  · exact ⟨hu, cenOne_enc, hv⟩
  · exact ⟨hu, hv, cenOne_enc⟩

/-- The largest and the smallest absolute value of a coordinate of a cell. -/
theorem uMax_bound {lo hi : Nat} {u : ℝ} (h1 : (lo : ℝ) ≤ DR * (u + 1)) (h2 : DR * (u + 1) ≤ (hi : ℝ)) :
    (2 * DR * u) ^ 2 ≤ ((uMax lo hi : Nat) : ℝ) ^ 2 ∧ ((uMin lo hi : Nat) : ℝ) ^ 2 ≤ (2 * DR * u) ^ 2 := by
  have hc : |2 * DR * u - (((Nat.add lo hi : Nat) : ℝ) - ((B1 : Nat) : ℝ))| ≤ ((Nat.sub hi lo : Nat) : ℝ) :=
    cenU_enc h1 h2
  have hr := natSub_nonneg hi lo
  have ea : ((absD (Nat.add lo hi) B1 : Nat) : ℝ) = |((Nat.add lo hi : Nat) : ℝ) - ((B1 : Nat) : ℝ)| :=
    absD_cast _ _
  have t1 := abs_sub_abs_le_abs_sub (2 * DR * u) (((Nat.add lo hi : Nat) : ℝ) - ((B1 : Nat) : ℝ))
  have t2 := abs_sub_abs_le_abs_sub (((Nat.add lo hi : Nat) : ℝ) - ((B1 : Nat) : ℝ)) (2 * DR * u)
  have e2 : |((Nat.add lo hi : Nat) : ℝ) - ((B1 : Nat) : ℝ) - 2 * DR * u|
      = |2 * DR * u - (((Nat.add lo hi : Nat) : ℝ) - ((B1 : Nat) : ℝ))| := abs_sub_comm _ _
  rw [e2] at t2
  have hmax : |2 * DR * u| ≤ ((uMax lo hi : Nat) : ℝ) := by
    have e : ((uMax lo hi : Nat) : ℝ) = ((absD (Nat.add lo hi) B1 : Nat) : ℝ) + ((Nat.sub hi lo : Nat) : ℝ) := by
      simp only [uMax, Nat.add_eq]
      push_cast
      rfl
    rw [e, ea]
    linarith
  have hmin : ((uMin lo hi : Nat) : ℝ) ≤ |2 * DR * u| := by
    refine natSub_le ?_ (abs_nonneg _)
    rw [ea]
    linarith
  constructor
  · rw [← sq_abs (2 * DR * u)]
    exact pow_le_pow_left₀ (abs_nonneg _) hmax 2
  · rw [← sq_abs (2 * DR * u)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmin 2

theorem nMax_cast (C : Cell) : ((nMax C : Nat) : ℝ)
    = (2 * DR) ^ 2 + ((uMax C.ul C.uh : Nat) : ℝ) ^ 2 + ((uMax C.vl C.vh : Nat) : ℝ) ^ 2 := by
  simp only [nMax, Nat.add_eq]
  push_cast
  rw [BT2_cast, sqN_cast, sqN_cast]

theorem nMin_cast (C : Cell) : ((nMin C : Nat) : ℝ)
    = (2 * DR) ^ 2 + ((uMin C.ul C.uh : Nat) : ℝ) ^ 2 + ((uMin C.vl C.vh : Nat) : ℝ) ^ 2 := by
  simp only [nMin, Nat.add_eq]
  push_cast
  rw [BT2_cast, sqN_cast, sqN_cast]

/-- The bounds of the test for the norm of a point of a cell. -/
theorem nMax_ge {C : Cell} {u v : ℝ} {z : Fin 3 → ℝ} (h : InCellAt C u v z) :
    (2 * DR) ^ 2 * dot3 z z ≤ ((nMax C : Nat) : ℝ) ∧ ((nMin C : Nat) : ℝ) ≤ (2 * DR) ^ 2 * dot3 z z := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨u1, u2⟩ := uMax_bound h1 h2
  obtain ⟨v1, v2⟩ := uMax_bound h3 h4
  rw [chart_norm, nMax_cast, nMin_cast]
  constructor <;> nlinarith

theorem nMax_pos (C : Cell) : (0 : ℝ) < ((nMax C : Nat) : ℝ) := by
  have hD := DR_pos
  rw [nMax_cast]
  positivity

/-- The comparison of the test `coreRej`, for real numbers. -/
theorem coreB_real {chi M L : Nat} (h : Nat.ble (Nat.mul (Nat.mul 4 (Nat.mul chi chi)) M) (sqN L) = true) :
    4 * ((chi : ℝ) * chi) * (M : ℝ) ≤ (L : ℝ) ^ 2 := by
  have n : 4 * (chi * chi) * M ≤ sqN L := Nat.le_of_ble_eq_true h
  have c : ((4 * (chi * chi) * M : Nat) : ℝ) ≤ ((sqN L : Nat) : ℝ) := by exact_mod_cast n
  rw [sqN_cast] at c
  push_cast at c
  exact c

/-- The comparison of the test `pairRej`, for real numbers. -/
theorem pairB_real {chi M M' L : Nat}
    (h : Nat.ble (Nat.add (Nat.mul (Nat.mul (Nat.mul chi chi) M) M') 1) (Nat.mul (sqN L) DD) = true) :
    (chi : ℝ) * chi * (M : ℝ) * (M' : ℝ) + 1 ≤ (L : ℝ) ^ 2 * DR ^ 2 := by
  have n : chi * chi * M * M' + 1 ≤ sqN L * DD := Nat.le_of_ble_eq_true h
  have c : ((chi * chi * M * M' + 1 : Nat) : ℝ) ≤ ((sqN L * DD : Nat) : ℝ) := by exact_mod_cast n
  have eDD : ((DD : Nat) : ℝ) = DR ^ 2 := by unfold DD DR; norm_num
  push_cast at c
  rw [sqN_cast, eDD] at c
  exact c

/-- A cell that lies in another one has its points. -/
theorem inCell_mono {C B : Cell} {u v : ℝ} {z : Fin 3 → ℝ} (hb : inCell C B = true) (h : InCellAt C u v z) :
    InCellAt B u v z := by
  obtain ⟨hax, r1⟩ := band_true hb
  obtain ⟨b1, r2⟩ := band_true r1
  obtain ⟨b2, r3⟩ := band_true r2
  obtain ⟨b3, b4⟩ := band_true r3
  obtain ⟨h1, h2, h3, h4, hz⟩ := h
  have eax : C.ax = B.ax := Nat.eq_of_beq_eq_true hax
  have c1 : (B.ul : ℝ) ≤ C.ul := by exact_mod_cast Nat.le_of_ble_eq_true b1
  have c2 : (C.uh : ℝ) ≤ B.uh := by exact_mod_cast Nat.le_of_ble_eq_true b2
  have c3 : (B.vl : ℝ) ≤ C.vl := by exact_mod_cast Nat.le_of_ble_eq_true b3
  have c4 : (C.vh : ℝ) ≤ B.vh := by exact_mod_cast Nat.le_of_ble_eq_true b4
  exact ⟨by linarith, by linarith, by linarith, by linarith, by rw [← eax]; exact hz⟩

/-- A point of a cell lies in one of its halves. -/
theorem half_cover {C : Cell} {u v : ℝ} {z : Fin 3 → ℝ} (d : Bool) (h : InCellAt C u v z) :
    InCellAt (halfL C d) u v z ∨ InCellAt (halfH C d) u v z := by
  obtain ⟨h1, h2, h3, h4, hz⟩ := h
  cases d with
  | false =>
    rcases le_total (DR * (u + 1)) (((Nat.div (Nat.add C.ul C.uh) 2 : Nat) : ℝ)) with hm | hm
    · exact Or.inl ⟨h1, hm, h3, h4, hz⟩
    · exact Or.inr ⟨hm, h2, h3, h4, hz⟩
  | true =>
    rcases le_total (DR * (v + 1)) (((Nat.div (Nat.add C.vl C.vh) 2 : Nat) : ℝ)) with hm | hm
    · exact Or.inl ⟨h1, h2, h3, hm, hz⟩
    · exact Or.inr ⟨h1, h2, hm, h4, hz⟩

theorem halfL_ax (C : Cell) (d : Bool) : (halfL C d).ax = C.ax := by cases d <;> rfl

theorem halfH_ax (C : Cell) (d : Bool) : (halfH C d).ax = C.ax := by cases d <;> rfl

/-! ## Rejections -/

/-- An accepted rejection of a cell by a vertex: for every point `z` of the cell and the coordinates `ξ` of
the vertex, `c² |z|² ≤ ⟨z, ξ⟩²`. -/
theorem coreRej_real {St CS CT u0 chi : Nat} {C : Cell} {j : Nat} {u v c : ℝ} {z ξ : Fin 3 → ℝ}
    (hb : coreRej St CS CT u0 chi C j = true) (hz : InCellAt C u v z)
    (hξ : V3Enc (2 * DR) (xV St CS CT u0 j) ξ) (hc0 : 0 ≤ c) (hc : DR * c ≤ (chi : ℝ)) :
    c ^ 2 * dot3 z z ≤ dot3 z ξ ^ 2 := by
  have hD := DR_pos
  have hd := dot_cen (zV_enc hz) hξ
  have hL := lowC_le hd
  obtain ⟨hn, -⟩ := nMax_ge hz
  have hn0 : 0 ≤ dot3 z z := by rw [hz.2.2.2.2, chart_norm]; positivity
  have hbr := coreB_real hb
  have hL0 : (0 : ℝ) ≤ ((lowC (dotP (zV C) (xV St CS CT u0 j)) (dotN (zV C) (xV St CS CT u0 j))
    (dotR (zV C) (xV St CS CT u0 j)) : Nat) : ℝ) := Nat.cast_nonneg _
  generalize ((lowC (dotP (zV C) (xV St CS CT u0 j)) (dotN (zV C) (xV St CS CT u0 j))
    (dotR (zV C) (xV St CS CT u0 j)) : Nat) : ℝ) = L at hL hbr hL0
  have hLsq : L ^ 2 ≤ (2 * DR * (2 * DR) * dot3 z ξ) ^ 2 := by
    rw [← sq_abs (2 * DR * (2 * DR) * dot3 z ξ)]
    exact pow_le_pow_left₀ hL0 hL 2
  have hchi : (DR * c) ^ 2 ≤ (chi : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
  -- `4 chi² nMax ≥ 4 (DR c)² (2 DR)² |z|²`
  have h1 : 4 * (DR * c) ^ 2 * ((2 * DR) ^ 2 * dot3 z z) ≤ 4 * ((chi : ℝ) * chi) * ((nMax C : Nat) : ℝ) := by
    have e : (chi : ℝ) * chi = (chi : ℝ) ^ 2 := by ring
    rw [e]
    have a1 : 0 ≤ (2 * DR) ^ 2 * dot3 z z := by positivity
    have a2 : 0 ≤ (chi : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul hchi hn a1 a2]
  have h2 : 4 * (DR * c) ^ 2 * ((2 * DR) ^ 2 * dot3 z z) ≤ (2 * DR * (2 * DR) * dot3 z ξ) ^ 2 := by linarith
  have e3 : 4 * (DR * c) ^ 2 * ((2 * DR) ^ 2 * dot3 z z) = (2 * DR) ^ 4 * (c ^ 2 * dot3 z z) := by ring
  have e4 : (2 * DR * (2 * DR) * dot3 z ξ) ^ 2 = (2 * DR) ^ 4 * dot3 z ξ ^ 2 := by ring
  rw [e3, e4] at h2
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- An accepted rejection of two cells: for all points `z`, `w` of them, `c² |z|² |w|² < ⟨z, w⟩²`. -/
theorem pairRej_real {chi : Nat} {A B : Cell} {u v u' v' c : ℝ} {z w : Fin 3 → ℝ}
    (hb : pairRej chi A B = true) (hz : InCellAt A u v z) (hw : InCellAt B u' v' w) (hc0 : 0 ≤ c)
    (hc : DR * c ≤ (chi : ℝ)) : c ^ 2 * (dot3 z z * dot3 w w) < dot3 z w ^ 2 := by
  have hD := DR_pos
  have hd := dot_cen (zV_enc hz) (zV_enc hw)
  have hL := lowC_le hd
  obtain ⟨hn, -⟩ := nMax_ge hz
  obtain ⟨hm, -⟩ := nMax_ge hw
  have hz0 : 0 ≤ dot3 z z := by rw [hz.2.2.2.2, chart_norm]; positivity
  have hw0 : 0 ≤ dot3 w w := by rw [hw.2.2.2.2, chart_norm]; positivity
  have hbr := pairB_real hb
  have hL0 : (0 : ℝ) ≤ ((lowC (dotP (zV A) (zV B)) (dotN (zV A) (zV B)) (dotR (zV A) (zV B)) : Nat) : ℝ) :=
    Nat.cast_nonneg _
  generalize ((lowC (dotP (zV A) (zV B)) (dotN (zV A) (zV B)) (dotR (zV A) (zV B)) : Nat) : ℝ) = L at hL hbr hL0
  have hLsq : L ^ 2 ≤ (2 * DR * (2 * DR) * dot3 z w) ^ 2 := by
    rw [← sq_abs (2 * DR * (2 * DR) * dot3 z w)]
    exact pow_le_pow_left₀ hL0 hL 2
  have hchi : (DR * c) ^ 2 ≤ (chi : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
  have h1 : (DR * c) ^ 2 * ((2 * DR) ^ 2 * dot3 z z) * ((2 * DR) ^ 2 * dot3 w w)
      ≤ (chi : ℝ) * chi * ((nMax A : Nat) : ℝ) * ((nMax B : Nat) : ℝ) := by
    have e : (chi : ℝ) * chi = (chi : ℝ) ^ 2 := by ring
    rw [e]
    have a1 : 0 ≤ (2 * DR) ^ 2 * dot3 z z := by positivity
    have a2 : 0 ≤ (2 * DR) ^ 2 * dot3 w w := by positivity
    have a3 : 0 ≤ (chi : ℝ) ^ 2 := by positivity
    have s1 := mul_le_mul hchi hn a1 a3
    have s2 := mul_le_mul s1 hm a2 (mul_nonneg a3 (Nat.cast_nonneg _))
    linarith
  have h2 : (DR * c) ^ 2 * ((2 * DR) ^ 2 * dot3 z z) * ((2 * DR) ^ 2 * dot3 w w)
      < (2 * DR * (2 * DR) * dot3 z w) ^ 2 * DR ^ 2 := by
    have := mul_le_mul_of_nonneg_right hLsq (sq_nonneg DR)
    linarith
  have e3 : (DR * c) ^ 2 * ((2 * DR) ^ 2 * dot3 z z) * ((2 * DR) ^ 2 * dot3 w w)
      = (2 * DR) ^ 4 * DR ^ 2 * (c ^ 2 * (dot3 z z * dot3 w w)) := by ring
  have e4 : (2 * DR * (2 * DR) * dot3 z w) ^ 2 * DR ^ 2 = (2 * DR) ^ 4 * DR ^ 2 * dot3 z w ^ 2 := by ring
  rw [e3, e4] at h2
  exact lt_of_mul_lt_mul_left h2 (by positivity)

/-! ## Unit vectors -/

/-- A unit vector that is a positive multiple of `z`, with `c² |z|² ≤ ⟨z, ξ⟩²`: its inner product with `ξ` has
an absolute value of at least `c`. -/
theorem unit_core {p z ξ : Fin 3 → ℝ} {lam c : ℝ} (hp : dot3 p p = 1) (hpz : ∀ i, p i = lam * z i)
    (h : c ^ 2 * dot3 z z ≤ dot3 z ξ ^ 2) : c ≤ |dot3 p ξ| := by
  have e1 : dot3 p ξ = lam * dot3 z ξ := by unfold dot3; rw [hpz 0, hpz 1, hpz 2]; ring
  have e2 : dot3 p p = lam ^ 2 * dot3 z z := by unfold dot3; rw [hpz 0, hpz 1, hpz 2]; ring
  have h2 : c ^ 2 ≤ dot3 p ξ ^ 2 := by
    rw [e1]
    have := mul_le_mul_of_nonneg_left h (sq_nonneg lam)
    have e : lam ^ 2 * (c ^ 2 * dot3 z z) = c ^ 2 * (lam ^ 2 * dot3 z z) := by ring
    rw [e, ← e2, hp] at this
    nlinarith
  rw [← sq_abs (dot3 p ξ)] at h2
  exact le_of_sq_le (abs_nonneg _) h2

/-- Two unit vectors that are positive multiples of `z` and `w`, with `c² |z|² |w|² < ⟨z, w⟩²`: their inner
product has an absolute value above `c`. -/
theorem unit_pair {p q z w : Fin 3 → ℝ} {lam mu c : ℝ} (hp : dot3 p p = 1) (hq : dot3 q q = 1)
    (hpz : ∀ i, p i = lam * z i) (hqw : ∀ i, q i = mu * w i)
    (h : c ^ 2 * (dot3 z z * dot3 w w) < dot3 z w ^ 2) : c < |dot3 p q| := by
  have e1 : dot3 p q = lam * mu * dot3 z w := by unfold dot3; rw [hpz 0, hpz 1, hpz 2, hqw 0, hqw 1, hqw 2]; ring
  have e2 : dot3 p p = lam ^ 2 * dot3 z z := by unfold dot3; rw [hpz 0, hpz 1, hpz 2]; ring
  have e3 : dot3 q q = mu ^ 2 * dot3 w w := by unfold dot3; rw [hqw 0, hqw 1, hqw 2]; ring
  have hl : 0 < lam ^ 2 := by
    rcases eq_or_ne lam 0 with h0 | h0
    · rw [e2, h0] at hp; norm_num at hp
    · positivity
  have hm : 0 < mu ^ 2 := by
    rcases eq_or_ne mu 0 with h0 | h0
    · rw [e3, h0] at hq; norm_num at hq
    · positivity
  have h2 : c ^ 2 < dot3 p q ^ 2 := by
    rw [e1]
    have := mul_lt_mul_of_pos_left h (mul_pos hl hm)
    have e : lam ^ 2 * mu ^ 2 * (c ^ 2 * (dot3 z z * dot3 w w)) = c ^ 2 * ((lam ^ 2 * dot3 z z) * (mu ^ 2 * dot3 w w)) := by
      ring
    rw [e, ← e2, ← e3, hp, hq] at this
    nlinarith
  rw [← sq_abs (dot3 p q)] at h2
  exact lt_of_sq_lt (abs_nonneg _) h2

/-! ## Charts -/

/-- A unit vector, or its negative, is a positive multiple of a point of one of the three whole charts. -/
theorem chart_exists {p : Fin 3 → ℝ} (hp : dot3 p p = 1) :
    ∃ (ax : Nat) (s lam u v : ℝ), ax < 3 ∧ (s = 1 ∨ s = -1) ∧ 0 < lam ∧ -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 ∧
      ∀ i, s * p i = lam * chartV ax u v i := by
  have hsum : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have := hp
    unfold dot3 at this
    linarith [this]
  -- the pivot: a coordinate of the largest absolute value
  have key : ∀ (a b d : ℝ), a ^ 2 + b ^ 2 + d ^ 2 = 1 → |b| ≤ |a| → |d| ≤ |a| →
      ∃ s lam u v : ℝ, (s = 1 ∨ s = -1) ∧ 0 < lam ∧ -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 ∧
        s * a = lam ∧ s * b = lam * u ∧ s * d = lam * v := by
    intro a b d hs hb hd
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hb hd
      have hb0 : b = 0 := abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
      have hd0 : d = 0 := abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))
      rw [h0, hb0, hd0] at hs
      norm_num at hs
    have hapos : 0 < |a| := abs_pos.mpr ha0
    have hub : |b / a| ≤ 1 := by rw [abs_div]; exact div_le_one_of_le₀ hb (abs_nonneg _)
    have hud : |d / a| ≤ 1 := by rw [abs_div]; exact div_le_one_of_le₀ hd (abs_nonneg _)
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · refine ⟨-1, |a|, b / a, d / a, Or.inr rfl, hapos, (abs_le.mp hub).1, (abs_le.mp hub).2,
        (abs_le.mp hud).1, (abs_le.mp hud).2, ?_, ?_, ?_⟩
      · rw [abs_of_neg hneg]; ring
      · rw [abs_of_neg hneg]; field_simp
      · rw [abs_of_neg hneg]; field_simp
    · refine ⟨1, |a|, b / a, d / a, Or.inl rfl, hapos, (abs_le.mp hub).1, (abs_le.mp hub).2,
        (abs_le.mp hud).1, (abs_le.mp hud).2, ?_, ?_, ?_⟩
      · rw [abs_of_pos hpos]; ring
      · rw [abs_of_pos hpos]; field_simp
      · rw [abs_of_pos hpos]; field_simp
  rcases le_total |p 1| |p 0| with h10 | h01
  · rcases le_total |p 2| |p 0| with h20 | h02
    · obtain ⟨s, lam, u, v, hs, hl, u1, u2, v1, v2, e0, e1, e2⟩ := key (p 0) (p 1) (p 2) hsum h10 h20
      refine ⟨0, s, lam, u, v, by norm_num, hs, hl, u1, u2, v1, v2, ?_⟩
      intro i
      show s * p i = lam * (![1, u, v] : Fin 3 → ℝ) i
      fin_cases i
      · simpa using e0
      · simpa using e1
      · simpa using e2
    · obtain ⟨s, lam, u, v, hs, hl, u1, u2, v1, v2, e0, e1, e2⟩ :=
        key (p 2) (p 0) (p 1) (by linarith) h02 (le_trans h10 h02)
      refine ⟨2, s, lam, u, v, by norm_num, hs, hl, u1, u2, v1, v2, ?_⟩
      intro i
      show s * p i = lam * (![u, v, 1] : Fin 3 → ℝ) i
      fin_cases i
      · simpa using e1
      · simpa using e2
      · simpa using e0
  · rcases le_total |p 2| |p 1| with h21 | h12
    · obtain ⟨s, lam, u, v, hs, hl, u1, u2, v1, v2, e0, e1, e2⟩ :=
        key (p 1) (p 0) (p 2) (by linarith) h01 h21
      refine ⟨1, s, lam, u, v, by norm_num, hs, hl, u1, u2, v1, v2, ?_⟩
      intro i
      show s * p i = lam * (![u, 1, v] : Fin 3 → ℝ) i
      fin_cases i
      · simpa using e1
      · simpa using e0
      · simpa using e2
    · obtain ⟨s, lam, u, v, hs, hl, u1, u2, v1, v2, e0, e1, e2⟩ :=
        key (p 2) (p 0) (p 1) (by linarith) (le_trans h01 h12) h12
      refine ⟨2, s, lam, u, v, by norm_num, hs, hl, u1, u2, v1, v2, ?_⟩
      intro i
      show s * p i = lam * (![u, v, 1] : Fin 3 → ℝ) i
      fin_cases i
      · simpa using e1
      · simpa using e2
      · simpa using e0

/-- The whole chart of an axis contains the points with coordinates in `[-1, 1]`. -/
theorem rootC_in {ax : Nat} {u v : ℝ} (u1 : -1 ≤ u) (u2 : u ≤ 1) (v1 : -1 ≤ v) (v2 : v ≤ 1) :
    InCellAt (rootC ax) u v (chartV ax u v) := by
  have hD := DR_pos
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · show ((0 : Nat) : ℝ) ≤ DR * (u + 1)
    have : 0 ≤ DR * (u + 1) := mul_nonneg hD.le (by linarith)
    simpa using this
  · show DR * (u + 1) ≤ ((B1 : Nat) : ℝ)
    rw [B1_cast]
    nlinarith
  · show ((0 : Nat) : ℝ) ≤ DR * (v + 1)
    have : 0 ≤ DR * (v + 1) := mul_nonneg hD.le (by linarith)
    simpa using this
  · show DR * (v + 1) ≤ ((B1 : Nat) : ℝ)
    rw [B1_cast]
    nlinarith

end LinePackings.Certificates.Map
