module

public import LinePackings.Arithmetic.AlgebraicParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Algebraic parameters of the two staggered pentagons -/

@[expose] public section

namespace LinePackings

noncomputable def elevenLatitude (c : ℝ) : ℝ :=
  Real.sqrt ((1+Real.sqrt 5-4*c)/(5+Real.sqrt 5))

theorem sqrt_five_bounds : (223/100 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 224/100 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  constructor <;> nlinarith only [hs, hs0]

theorem root11_bounds {c : ℝ} (hc : IsRoot11 c) : (357/500 : ℝ) < c ∧ c < 143/200 := by
  exact ⟨by linarith only [hc.1], by linarith only [hc.2.1]⟩

/-- The selected real sextic root satisfies the positive-square-root cubic factor. -/
theorem root11_cubic {c : ℝ} (hc : IsRoot11 c) :
    5*c^3+(100+45*Real.sqrt 5)*c^2-(45+20*Real.sqrt 5)*c-20-9*Real.sqrt 5 = 0 := by
  let A := 5*c^3+100*c^2-45*c-20
  let B := 45*c^2-20*c-9
  have hb := root11_bounds hc
  have hc0 : 0 ≤ c := by linarith only [hb.1]
  have hc2lo := pow_lt_pow_left₀ hb.1 (by norm_num : (0 : ℝ) ≤ 357/500) (by decide : 2 ≠ 0)
  have hc2hi := pow_lt_pow_left₀ hb.2 hc0 (by decide : 2 ≠ 0)
  have hc3lo := pow_lt_pow_left₀ hb.1 (by norm_num : (0 : ℝ) ≤ 357/500) (by decide : 3 ≠ 0)
  have hA : 0 < A := by dsimp [A]; nlinarith only [hc3lo, hc2lo, hb.2]
  have hB : B < 0 := by dsimp [B]; nlinarith only [hc2hi, hb.1]
  have hs0 : 0 < Real.sqrt (5 : ℝ) := by positivity
  have hminus : 0 < A-Real.sqrt 5*B := sub_pos.mpr ((mul_neg_of_pos_of_neg hs0 hB).trans hA)
  have hprod : (A+Real.sqrt 5*B)*(A-Real.sqrt 5*B) = 0 := by
    calc
      _ = A^2-(Real.sqrt 5)^2*B^2 := by ring
      _ = 5*polynomial11 c := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        dsimp [A, B, polynomial11]
        ring
      _ = 0 := by rw [hc.2.2]; ring
  have hplus := (mul_eq_zero.mp hprod).resolve_right hminus.ne'
  dsimp [A, B] at hplus
  nlinarith only [hplus]

private theorem latitude_squared_formula (c : ℝ) :
    (1+Real.sqrt 5-4*c)/(5+Real.sqrt 5) = Real.sqrt 5*(c+1)/5-c := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  apply (div_eq_iff (by positivity : 5+Real.sqrt (5 : ℝ) ≠ 0)).mpr
  nlinarith only [hs, congrArg (fun x : ℝ => c*x) hs]

theorem elevenLatitude_sq {c : ℝ} (hc : IsRoot11 c) :
    (elevenLatitude c)^2 = Real.sqrt 5*(c+1)/5-c := by
  have hb := root11_bounds hc
  have hs := sqrt_five_bounds
  have hnum : 0 < 1+Real.sqrt 5-4*c := by linarith only [hb.2, hs.1]
  rw [elevenLatitude, Real.sq_sqrt (div_pos hnum (by positivity)).le,
    latitude_squared_formula]

theorem elevenLatitude_bounds {c : ℝ} (hc : IsRoot11 c) :
    (1/5 : ℝ) < elevenLatitude c ∧ elevenLatitude c < 1/4 := by
  have hb := root11_bounds hc
  have hs := sqrt_five_bounds
  have ha := elevenLatitude_sq hc
  have ha0 : 0 ≤ elevenLatitude c := Real.sqrt_nonneg _
  have hlo := mul_lt_mul_of_pos_right hs.1 (show 0 < c+1 by linarith only [hb.1])
  have hhi := mul_lt_mul_of_pos_right hs.2 (show 0 < c+1 by linarith only [hb.1])
  constructor <;> nlinarith only [ha, ha0, hlo, hhi, hb.1, hb.2]

theorem eleven_outer_diagonal {c : ℝ} (hc : IsRoot11 c) :
    (elevenLatitude c)^2-(1-(elevenLatitude c)^2)*((1+Real.sqrt 5)/4) = -c := by
  rw [elevenLatitude_sq hc]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith only [hs, congrArg (fun x : ℝ => c*x) hs]

namespace ElevenRing

/-- Cosine of half the azimuthal gap between consecutive inner vertices. -/
noncomputable def halfGapCos : ℝ := (1 + Real.sqrt 5) / 4

/-- Latitude of the second common contact of two consecutive inner vertices. -/
noncomputable def height (c : ℝ) : ℝ :=
  (c^2 - (1-c^2)*halfGapCos^2) / (c^2 + (1-c^2)*halfGapCos^2)

theorem halfGapCos_pos : 0 < halfGapCos := by
  dsimp only [halfGapCos]
  linarith only [Real.sqrt_nonneg (5 : ℝ)]

theorem one_sub_sq_pos {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) : 0 < 1-c^2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one c).mpr (abs_lt.mpr ⟨by linarith only [hc.1], hc.2⟩))

theorem denom_pos {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) :
    0 < c^2 + (1-c^2)*halfGapCos^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg c)
    (mul_pos (one_sub_sq_pos hc) (sq_pos_of_pos halfGapCos_pos))

theorem height_pos {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) : 0 < height c := by
  have hv : halfGapCos^2 < 2/3 := by
    unfold halfGapCos
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sqrt_five_bounds.2]
  have hc2 : (2/5 : ℝ) < c^2 := by
    nlinarith only [pow_lt_pow_left₀ hc.1 (by norm_num : (0 : ℝ) ≤ 69/100) (by decide : 2 ≠ 0)]
  have hprod := mul_lt_mul_of_pos_left hv (one_sub_sq_pos hc)
  exact div_pos (by linarith only [hprod, hc2]) (denom_pos hc)

theorem height_lt_one {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) : height c < 1 :=
  (div_lt_one (denom_pos hc)).mpr (by
    linarith only [mul_pos (one_sub_sq_pos hc) (sq_pos_of_pos halfGapCos_pos)])

theorem radius_sq {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) :
    (Real.sqrt (1-(height c)^2))^2 = 1-(height c)^2 := by
  apply Real.sq_sqrt
  nlinarith only [height_pos hc,height_lt_one hc]

/-- The reflected point at the middle azimuth has scalar product `c` with both neighbors. -/
theorem nearest_contact {c : ℝ} (hc : c ∈ Set.Ioo (69/100 : ℝ) 1) :
    height c*c + halfGapCos*Real.sqrt (1-(height c)^2)*Real.sqrt (1-c^2) = c := by
  have h := (div_eq_iff (denom_pos hc).ne').mp (rfl : height c = _)
  have he : (1-c^2)*halfGapCos^2*(1+height c) = c^2*(1-height c) := by linarith only [h]
  have hr : (halfGapCos*Real.sqrt (1-(height c)^2)*Real.sqrt (1-c^2))^2 =
      (c*(1-height c))^2 := by
    rw [mul_pow, mul_pow, radius_sq hc, Real.sq_sqrt (one_sub_sq_pos hc).le]
    linarith only [congrArg (fun u : ℝ => u*(1-height c)) he]
  have hc0 : 0 ≤ c := by linarith only [hc.1]
  have hs := (sq_eq_sq₀ (mul_nonneg (mul_nonneg halfGapCos_pos.le (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (mul_nonneg hc0 (sub_nonneg.mpr (height_lt_one hc).le))).mp hr
  linarith only [hs]

/-- At the prescribed root, the squared latitude identity factors through the
cubic over ℚ(√5). Positivity selects the same latitude as the coordinates of `elevenLines`. -/
theorem height_eq_elevenLatitude {c : ℝ} (hc : IsRoot11 c) :
    height c = elevenLatitude c := by
  let s := Real.sqrt (5 : ℝ)
  let w := (3+s)/8
  let d := c^2 + (1-c^2)*w
  let n := c^2 - (1-c^2)*w
  have hb := root11_bounds hc
  have hI : c ∈ Set.Ioo (69/100 : ℝ) 1 := ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
  have hs : s^2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs3 : s^3 = 5*s := by rw [pow_succ, hs]
  have hw : halfGapCos^2 = w := by
    change ((1+s)/4)^2 = (3+s)/8
    linarith only [hs]
  have hd : 0 < d := by simpa only [d, ← hw] using denom_pos hI
  have hheight : height c = n/d := by rw [height, hw]
  have hn : 0 < n := (div_pos_iff_of_pos_right hd).mp (hheight ▸ height_pos hI)
  have certificate : n^2 - (elevenLatitude c)^2*d^2 =
      (5*c^3+(100+45*s)*c^2-(45+20*s)*c-20-9*s) *
        ((5-2*s)*c^2+(7-3*s)*c+2-s)/40 := by
    rw [elevenLatitude_sq hc]
    change n^2 - (s*(c+1)/5-c)*d^2 = _
    dsimp only [n,d,w]
    ring_nf
    rw [hs, hs3]
    ring
  rw [show 5*c^3+(100+45*s)*c^2-(45+20*s)*c-20-9*s = 0 from root11_cubic hc,
    zero_mul, zero_div] at certificate
  have ha : 0 ≤ elevenLatitude c := Real.sqrt_nonneg _
  apply hheight.trans ((div_eq_iff hd.ne').mpr ?_)
  exact (sq_eq_sq₀ hn.le (mul_nonneg ha hd.le)).mp
    (by rw [mul_pow]; exact sub_eq_zero.mp certificate)

end ElevenRing

/-- The ten cross-ring nearest-neighbor scalar products have the selected positive sign. -/
theorem eleven_nearest_ring_contact {c : ℝ} (hc : IsRoot11 c) :
    elevenLatitude c*c+((1+Real.sqrt 5)/4)*
      Real.sqrt (1-(elevenLatitude c)^2)*Real.sqrt (1-c^2) = c := by
  have hb := root11_bounds hc
  have hI : c ∈ Set.Ioo (69/100 : ℝ) 1 := ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
  simpa only [ElevenRing.height_eq_elevenLatitude hc, ElevenRing.halfGapCos] using
    ElevenRing.nearest_contact hI

end LinePackings
