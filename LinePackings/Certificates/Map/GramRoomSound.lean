module

public import LinePackings.Certificates.Map.GramRoomKernel
public import LinePackings.Certificates.Map.GramRoomStatement
public import LinePackings.Certificates.Map.Room
public import LinePackings.Certificates.Map.GramPairSound

/-!
# Trees whose leaves may end without room for a further line: the soundness

`gramRB_sound`: if the test of `LinePackings.Certificates.Map.GramRoomKernel` accepts a hint for a map, then the statement
`GramNoRoom` holds: no configuration of the map leaves room for a further line.

* The pairs of natural numbers of the test are differences: `one_cast`, `pm_cast`, `det_cast`, `h0_cast`,
  `h1_cast`, `h2_cast`, `sg_cast`, `nu_cast` identify them with the polynomials of `LinePackings.Certificates.Map.Room` at the
  middles of the ranges, at the scale `T = 2^49`.
* `enc_ap`: a range in `[-3/4, 3/4]` that encloses `v` gives the middle and the radius of `T v` (`Ap`).
* `sgnB_sound`: an accepted code of a vertex gives `VertexOk`; the variation of the polynomials on the ranges
  is bounded by `gdetH_ap`, `sigH_ap`, `numH_ap`, and `vertexOk_scaled` removes the scale.
* `roomB_sound`: a state that satisfies the invariant and passes `roomB` leaves no room, by `no_room`.
* `vfin_sound`: the fold over accepted claims keeps the invariant.
-/

public section

namespace LinePackings.Certificates.Map

/-! ## Casts -/

theorem BT2_cast : ((BT2 : Nat) : ℝ) = (2 * DR) ^ 2 := by unfold BT2 DR; norm_num

theorem BT3_cast : ((BT3 : Nat) : ℝ) = (2 * DR) ^ 3 := by unfold BT3 DR; norm_num

theorem selS_true (p n : Nat) : selS true p n = p := rfl

theorem selS_false (p n : Nat) : selS false p n = n := rfl

theorem sg_pm (s : Bool) : sg s = 1 ∨ sg s = -1 := by
  cases s
  · exact Or.inr sg_false
  · exact Or.inl sg_true

theorem add3_cast (a b c : Nat) : ((Nat.add (Nat.add a b) c : Nat) : ℝ) = (a : ℝ) + b + c := by
  show ((a + b + c : Nat) : ℝ) = _
  rw [Nat.cast_add, Nat.cast_add]

theorem one_cast (v : Nat) :
    ((oneP v : Nat) : ℝ) - ((oneN v : Nat) : ℝ) = (2 * DR) ^ 2 - ((v : ℝ) - 4 * DR) ^ 2 := by
  simp only [oneP, oneN, dpP, dpN, Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [BT2_cast, B2_cast]
  ring

theorem pm_cast (v p q : Nat) :
    ((pmP p q : Nat) : ℝ) - ((pmN v p q : Nat) : ℝ)
      = ((p : ℝ) - 4 * DR) * ((q : ℝ) - 4 * DR) - 2 * DR * ((v : ℝ) - 4 * DR) := by
  simp only [pmP, pmN, dpP, dpN, Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [B1_cast, B2_cast]
  ring

theorem det_cast (a b c : Nat) :
    ((tDP a b c : Nat) : ℝ) - ((tDN a b c : Nat) : ℝ)
      = gdetH (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) := by
  simp only [tDP, tDN, dpP, dpN, Nat.add_eq, Nat.mul_eq, gdetH]
  push_cast
  rw [BT3_cast, B1_cast, B2_cast]
  ring

theorem ad_cast (sb sd : Bool) (AP AN PP PN QP QN : Nat) :
    ((adP sb sd AP PP PN QP QN : Nat) : ℝ) - ((adN sb sd AN PP PN QP QN : Nat) : ℝ)
      = ((AP : ℝ) - AN) + sg sb * ((PP : ℝ) - PN) + sg sd * ((QP : ℝ) - QN) := by
  cases sb <;> cases sd <;>
    simp only [adP, adN, selS_true, selS_false, sg_true, sg_false, Nat.add_eq] <;> push_cast <;> ring

theorem h0_cast (sb sd : Bool) (a b c : Nat) :
    ((h0P sb sd a b c : Nat) : ℝ) - ((h0N sb sd a b c : Nat) : ℝ)
      = adj0H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd) := by
  unfold h0P h0N adj0H
  rw [ad_cast, one_cast, pm_cast, pm_cast]

theorem h1_cast (sb sd : Bool) (a b c : Nat) :
    ((h1P sb sd a b c : Nat) : ℝ) - ((h1N sb sd a b c : Nat) : ℝ)
      = adj1H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd) := by
  unfold h1P h1N adj1H
  rw [ad_cast, pm_cast, one_cast, pm_cast]

theorem h2_cast (sb sd : Bool) (a b c : Nat) :
    ((h2P sb sd a b c : Nat) : ℝ) - ((h2N sb sd a b c : Nat) : ℝ)
      = adj2H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd) := by
  unfold h2P h2N adj2H
  rw [ad_cast, pm_cast, pm_cast, one_cast]

theorem sg_cast (sb sd : Bool) (a b c : Nat) :
    ((sgP sb sd a b c : Nat) : ℝ) - ((sgN sb sd a b c : Nat) : ℝ)
      = adj0H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd)
        + sg sb * adj1H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd)
        + sg sd * adj2H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd) := by
  unfold sgP sgN
  rw [ad_cast, h0_cast, h1_cast, h2_cast]

theorem nu_cast (sb sd : Bool) (a b c e1 e2 e3 : Nat) :
    ((nuP sb sd a b c e1 e2 e3 : Nat) : ℝ) - ((nuN sb sd a b c e1 e2 e3 : Nat) : ℝ)
      = adj0H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd)
          * ((e1 : ℝ) - 4 * DR)
        + adj1H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd)
          * ((e2 : ℝ) - 4 * DR)
        + adj2H (2 * DR) ((a : ℝ) - 4 * DR) ((b : ℝ) - 4 * DR) ((c : ℝ) - 4 * DR) (sg sb) (sg sd)
          * ((e3 : ℝ) - 4 * DR) := by
  rw [← h0_cast, ← h1_cast, ← h2_cast]
  simp only [nuP, nuN, dpP, dpN, Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [B2_cast]
  ring

/-! ## The comparisons of the test as inequalities of real numbers -/

theorem detNegB_real {dP dN rs : Nat} (h : detNegB dP dN rs = true) :
    16 * ((dP : ℝ) - dN) + 42 * (rs : ℝ) * (2 * DR) ^ 2 ≤ 0 := by
  have n : 16 * dP + 42 * rs * BT2 ≤ 16 * dN := Nat.le_of_ble_eq_true h
  have c : ((16 * dP + 42 * rs * BT2 : Nat) : ℝ) ≤ ((16 * dN : Nat) : ℝ) := by exact_mod_cast n
  push_cast at c
  rw [BT2_cast] at c
  linarith

theorem detPosB_real {dP dN rs : Nat} (h : detPosB dP dN rs = true) :
    42 * (rs : ℝ) * (2 * DR) ^ 2 < 16 * ((dP : ℝ) - dN) := by
  have n : 16 * dN + 42 * rs * BT2 + 1 ≤ 16 * dP := Nat.le_of_ble_eq_true h
  have c : ((16 * dN + 42 * rs * BT2 + 1 : Nat) : ℝ) ≤ ((16 * dP : Nat) : ℝ) := by exact_mod_cast n
  push_cast at c
  rw [BT2_cast] at c
  linarith

theorem vtxNormB_real {chi dP dN rs sP sN : Nat} (h : vtxNormB chi dP dN rs sP sN = true) :
    0 ≤ 16 * ((dP : ℝ) - dN) - 42 * (rs : ℝ) * (2 * DR) ^ 2 ∧
    4 * (chi : ℝ) ^ 2 * (16 * ((sP : ℝ) - sN) + 104 * (rs : ℝ) * (2 * DR))
      ≤ 2 * DR * (16 * ((dP : ℝ) - dN) - 42 * (rs : ℝ) * (2 * DR) ^ 2) := by
  obtain ⟨h1, h2⟩ := band_true h
  have n1 : 16 * dN + 42 * rs * BT2 ≤ 16 * dP := Nat.le_of_ble_eq_true h1
  have n2 : 4 * (chi * chi) * (16 * sP + 104 * rs * B1) + B1 * (16 * dN + 42 * rs * BT2)
      ≤ B1 * (16 * dP) + 4 * (chi * chi) * (16 * sN) := Nat.le_of_ble_eq_true h2
  have c1 : ((16 * dN + 42 * rs * BT2 : Nat) : ℝ) ≤ ((16 * dP : Nat) : ℝ) := by exact_mod_cast n1
  have c2 : ((4 * (chi * chi) * (16 * sP + 104 * rs * B1) + B1 * (16 * dN + 42 * rs * BT2) : Nat) : ℝ)
      ≤ ((B1 * (16 * dP) + 4 * (chi * chi) * (16 * sN) : Nat) : ℝ) := by exact_mod_cast n2
  push_cast at c1 c2
  rw [BT2_cast] at c1 c2
  rw [B1_cast] at c2
  constructor <;> linarith

theorem cutB_real {dP dN rs rg nP nN : Nat} (h : cutB dP dN rs rg nP nN = true) :
    (67 * (rg : ℝ) + 120 * (rs : ℝ)) * (2 * DR) ^ 2 < 16 * ((nP : ℝ) - nN) - 16 * ((dP : ℝ) - dN) := by
  have n : 16 * nN + 16 * dP + (67 * rg + 120 * rs) * BT2 + 1 ≤ 16 * nP + 16 * dN := Nat.le_of_ble_eq_true h
  have c : ((16 * nN + 16 * dP + (67 * rg + 120 * rs) * BT2 + 1 : Nat) : ℝ) ≤ ((16 * nP + 16 * dN : Nat) : ℝ) := by
    exact_mod_cast n
  push_cast at c
  rw [BT2_cast] at c
  linarith

/-- A range in `[-3/4, 3/4]` that encloses `v`: the middle and the radius of `T v`, for `T = 2^49`. -/
theorem enc_ap {R : Nat} {v : ℝ} (h : Enc R v) (hb : in34 R = true) :
    Ap (3 / 4 * (2 * DR)) (2 * DR * v) ((mP R : ℝ) - 4 * DR) (rad R : ℝ) := by
  have hD := DR_pos
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b1, b2⟩ := band_true hb
  have n1 : 5 * DN ≤ 4 * rLo R := Nat.le_of_ble_eq_true b1
  have n2 : 4 * rHi R ≤ 11 * DN := Nat.le_of_ble_eq_true b2
  have c1 : ((5 * DN : Nat) : ℝ) ≤ ((4 * rLo R : Nat) : ℝ) := by exact_mod_cast n1
  have c2 : ((4 * rHi R : Nat) : ℝ) ≤ ((11 * DN : Nat) : ℝ) := by exact_mod_cast n2
  push_cast at c1 c2
  rw [DN_cast] at c1 c2
  have hle : rLo R ≤ rHi R := by
    have : (rLo R : ℝ) ≤ (rHi R : ℝ) := le_trans h1 h2
    exact_mod_cast this
  have em : ((mP R : Nat) : ℝ) = (rLo R : ℝ) + (rHi R : ℝ) := by
    show ((rLo R + rHi R : Nat) : ℝ) = _
    rw [Nat.cast_add]
  have er : ((rad R : Nat) : ℝ) = (rHi R : ℝ) - (rLo R : ℝ) := by
    show ((rHi R - rLo R : Nat) : ℝ) = _
    rw [Nat.cast_sub hle]
  rw [em, er]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ## A vertex -/

section Vertex

variable {n St chi : Nat} {c : ℝ} {g : Nat → Nat → ℝ}

theorem slot_ap (hE : ∀ p q, p < n → q < n → Enc (slot St p q) (g p q)) {p q : Nat} (hp : p < n) (hq : q < n)
    (hb : in34 (slot St p q) = true) :
    Ap (3 / 4 * (2 * DR)) (2 * DR * g p q) ((mP (slot St p q) : ℝ) - 4 * DR) (rad (slot St p q) : ℝ) :=
  enc_ap (hE p q hp hq) hb

/-- An accepted code of the vertex of a triple with the signs `(1, sb, sd)`. The numbers `xa`, `ya`, `za`
are the sums of the ends of the ranges of the triple, and `rs` is the sum of their widths. -/
theorem sgnB_sound {u v w xa ya za rs : Nat} {ρx ρy ρz : ℝ} {sb sd : Bool} {H : Nat} (hc0 : 0 ≤ c)
    (hc : DR * c ≤ (chi : ℝ)) (hE : ∀ p q, p < n → q < n → Enc (slot St p q) (g p q))
    (hu : u < n) (hv : v < n) (hw : w < n)
    (hx : Ap (3 / 4 * (2 * DR)) (2 * DR * g u v) ((xa : ℝ) - 4 * DR) ρx)
    (hy : Ap (3 / 4 * (2 * DR)) (2 * DR * g u w) ((ya : ℝ) - 4 * DR) ρy)
    (hz : Ap (3 / 4 * (2 * DR)) (2 * DR * g v w) ((za : ℝ) - 4 * DR) ρz)
    (hrs : (rs : ℝ) = ρx + ρy + ρz)
    (h : sgnB n St u v w chi xa ya za rs sb sd H = true) : VertexOk n c g u v w (sg sb) (sg sd) := by
  have hD := DR_pos
  have hT : (0 : ℝ) < 2 * DR := by linarith
  obtain ⟨d1, d2⟩ := abs_le.mp (gdetH_ap hT.le hx hy hz)
  refine vertexOk_scaled hT (sg_pm sb) (sg_pm sd) ?_
  have h' : (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (cutJ (Nat.beq (Nat.land H 3) 2) n St u v w (Nat.land (Nat.shiftRight H 2) 15) xa ya za rs sb sd)
        (vtxNormB chi (tDP xa ya za) (tDN xa ya za) rs (sgP sb sd xa ya za) (sgN sb sd xa ya za))
        (Nat.beq (Nat.land H 3) 1))
      (detNegB (tDP xa ya za) (tDN xa ya za) rs)
      (Nat.beq (Nat.land H 3) 0)) = true := h
  cases k0 : Nat.beq (Nat.land H 3) 0 with
  | true =>
    rw [k0] at h'
    have e := detNegB_real h'
    rw [det_cast, hrs] at e
    left
    linarith
  | false =>
    rw [k0] at h'
    cases k1 : Nat.beq (Nat.land H 3) 1 with
    | true =>
      rw [k1] at h'
      obtain ⟨s1, s2⟩ := vtxNormB_real h'
      rw [det_cast, hrs] at s1
      rw [det_cast, sg_cast, hrs] at s2
      obtain ⟨g1, g2⟩ := abs_le.mp (sigH_ap hT.le (sg_pm sb) (sg_pm sd) hx hy hz)
      right
      left
      refine short_real hT hc0 (by linarith) ?_ s2 s1 ?_
      · linarith
      · linarith
    | false =>
      rw [k1] at h'
      have h'' : cutJ (Nat.beq (Nat.land H 3) 2) n St u v w (Nat.land (Nat.shiftRight H 2) 15) xa ya za rs sb sd
          = true := h'
      generalize Nat.land (Nat.shiftRight H 2) 15 = j at h''
      generalize Nat.beq (Nat.land H 3) 2 = pos at h''
      obtain ⟨hj, r1⟩ := band_true h''
      obtain ⟨b1, r2⟩ := band_true r1
      obtain ⟨b2, r3⟩ := band_true r2
      obtain ⟨b3, hcut⟩ := band_true r3
      have hjn : j < n := by
        have : j + 1 ≤ n := Nat.le_of_ble_eq_true hj
        omega
      have q1 := slot_ap hE hu hjn b1
      have q2 := slot_ap hE hv hjn b2
      have q3 := slot_ap hE hw hjn b3
      obtain ⟨n1, n2⟩ := abs_le.mp (numH_ap hT.le (sg_pm sb) (sg_pm sd) hx hy hz q1 q2 q3)
      have e := cutB_real hcut
      rw [det_cast, hrs, add3_cast] at e
      have e2 := nu_cast sb sd xa ya za (mP (slot St u j)) (mP (slot St v j)) (mP (slot St w j))
      right
      right
      refine ⟨j, hjn, ?_⟩
      cases pos with
      | true =>
        rw [selS_true, selS_true] at e
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        linarith
      | false =>
        rw [selS_false, selS_false] at e
        refine lt_of_lt_of_le ?_ (neg_le_abs _)
        linarith

/-- An accepted triple: all four vertices. -/
theorem tripB_sound {u v w H : Nat} (hc0 : 0 ≤ c) (hc : DR * c ≤ (chi : ℝ))
    (hE : ∀ p q, p < n → q < n → Enc (slot St p q) (g p q)) (hu : u < n) (hv : v < n) (hw : w < n)
    (h : tripB n St chi u v w H = true) :
    ∀ b d : ℝ, (b = 1 ∨ b = -1) → (d = 1 ∨ d = -1) → VertexOk n c g u v w b d := by
  obtain ⟨bX, r1⟩ := band_true h
  obtain ⟨bY, r2⟩ := band_true r1
  obtain ⟨bZ, r3⟩ := band_true r2
  obtain ⟨h11, r4⟩ := band_true r3
  obtain ⟨h10, r5⟩ := band_true r4
  obtain ⟨h01, h00⟩ := band_true r5
  have hx := slot_ap hE hu hv bX
  have hy := slot_ap hE hu hw bY
  have hz := slot_ap hE hv hw bZ
  have hrs := add3_cast (rad (slot St u v)) (rad (slot St u w)) (rad (slot St v w))
  have key : ∀ (sb sd : Bool) (K : Nat), sgnB n St u v w chi (mP (slot St u v)) (mP (slot St u w))
      (mP (slot St v w)) (Nat.add (Nat.add (rad (slot St u v)) (rad (slot St u w))) (rad (slot St v w)))
      sb sd K = true → VertexOk n c g u v w (sg sb) (sg sd) :=
    fun sb sd K hh => sgnB_sound hc0 hc hE hu hv hw hx hy hz hrs hh
  intro b d hb hd
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
  · have := key true true _ h11
    rwa [sg_true] at this
  · have := key true false _ h10
    rwa [sg_true, sg_false] at this
  · have := key false true _ h01
    rwa [sg_false, sg_true] at this
  · have := key false false _ h00
    rwa [sg_false] at this

/-- An accepted independent triple has a positive Gram determinant. -/
theorem indepB_sound {u v w : Nat} (hE : ∀ p q, p < n → q < n → Enc (slot St p q) (g p q))
    (h : indepB n St u v w = true) : u < n ∧ v < n ∧ w < n ∧ 0 < gdet (g u v) (g u w) (g v w) := by
  have hD := DR_pos
  have hT : (0 : ℝ) < 2 * DR := by linarith
  obtain ⟨hu, r1⟩ := band_true h
  obtain ⟨hv, r2⟩ := band_true r1
  obtain ⟨hw, r3⟩ := band_true r2
  obtain ⟨bX, r4⟩ := band_true r3
  obtain ⟨bY, r5⟩ := band_true r4
  obtain ⟨bZ, hpos⟩ := band_true r5
  have hu' : u < n := by
    have : u + 1 ≤ n := Nat.le_of_ble_eq_true hu
    omega
  have hv' : v < n := by
    have : v + 1 ≤ n := Nat.le_of_ble_eq_true hv
    omega
  have hw' : w < n := by
    have : w + 1 ≤ n := Nat.le_of_ble_eq_true hw
    omega
  obtain ⟨d1, d2⟩ := abs_le.mp (gdetH_ap hT.le (slot_ap hE hu' hv' bX) (slot_ap hE hu' hw' bY)
    (slot_ap hE hv' hw' bZ))
  have e := detPosB_real hpos
  rw [det_cast, add3_cast] at e
  have pos : 0 < gdetH (2 * DR) (2 * DR * g u v) (2 * DR * g u w) (2 * DR * g v w) := by linarith
  rw [gdetH_scale] at pos
  refine ⟨hu', hv', hw', ?_⟩
  by_contra hn
  have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hT 3).le (not_lt.mp hn)
  linarith

end Vertex

/-! ## A state -/

section Room

variable {P : GPar} {t : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ}

/-- A state that satisfies the invariant and passes the test leaves no room for a further line. -/
theorem roomB_sound {chi St X : Nat} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hI : SInv t (gmat x) St)
    (hc0 : 0 < c) (hc : DR * c ≤ (chi : ℝ)) (h : roomB t chi St X = true) : ¬ HasRoom (nv t) c x := by
  have hE : ∀ p q, p < nv t → q < nv t → Enc (slot St p q) ((fun i j => dot3 (x i) (x j)) p q) := by
    intro p q hp hq
    have := hI p q hp hq
    rwa [gg_gmat hx hp] at this
  obtain ⟨hind, hall⟩ := band_true h
  refine no_room hc0 hx ?_ ?_
  · obtain ⟨hu, hv, hw, gpos⟩ := indepB_sound hE hind
    have gpos' : 0 < gdet (dot3 (x _) (x _)) (dot3 (x _) (x _)) (dot3 (x _) (x _)) := gpos
    rw [gdet_eq_sq (hx _ hu) (hx _ hv) (hx _ hw)] at gpos'
    refine ⟨_, _, _, hu, hv, hw, fun h0 => ?_⟩
    rw [h0] at gpos'
    norm_num at gpos'
  · intro u v w huv hvw hw b d hb hd
    have h3 := allLt_true (allLt_true (allLt_true hall w hw) v hvw) u huv
    exact tripB_sound hc0.le hc hE (by omega) (by omega) hw h3 b d hb hd

end Room

/-- **Soundness of the test with leaves that end without room.** If the test accepts a hint for the map `t`,
then no configuration of unit vectors of `ℝ³` whose determinants have the signs that the map prescribes and
whose inner products satisfy the system of `t` with the range `P` of the coherence leaves room for a further
line: no unit vector has inner products of an absolute value below the coherence with all of them. -/
theorem gramRB_sound {P : GPar} {t h : Nat} (hb : gramRB P t h = true) : GramNoRoom P t := by
  intro c x hx hR hS
  refine gramOG_sound (Q := ¬ HasRoom (nv t) c x) (plain := plainR t) ?_ hb hR hS
  intro L mo fs hO hF hnv hwf clo chi St m X hc1 h35 h1 h2 hchi hle hI hp
  have hp' : (Bool.rec (motive := fun _ => Bool)
      (vfold true L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (vfin (roomB t chi) L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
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
    have c35 : ((3 * DN : Nat) : ℝ) ≤ ((5 * clo : Nat) : ℝ) := by exact_mod_cast h35
    push_cast at c35
    rw [DN_cast] at c35
    have hc0 : 0 < c := by
      by_contra hneg
      have := mul_nonpos_of_nonneg_of_nonpos hD.le (not_lt.mp hneg)
      linarith
    exact roomB_sound hx hI' hc0 h2 hfin

/-- The maps with the indices `is` of a table leave no room for a further line. -/
theorem gramRChunk_sound {P : GPar} {tab is hs : List Nat} (h : gramRChunk P tab is hs = true) :
    ∀ i ∈ is, GramNoRoom P (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramRB P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramRB_sound hh

end LinePackings.Certificates.Map
