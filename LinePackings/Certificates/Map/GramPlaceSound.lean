module

public import LinePackings.Certificates.Map.Cells
public import LinePackings.Certificates.Map.GramPlaceStatement
public import LinePackings.Certificates.Map.GramNearSound
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Trees whose leaves may end with a cover of the places of the missing lines: the soundness

`gramQB_sound` and `gramQXB_sound`: if the test of `LinePackings.Certificates.Map.GramPlaceKernel` accepts a hint for a map,
then the statement `GramPlace`, or `GramNoPlace` for the test without boxes, holds.

* `TupOk`: every configuration with further lines in the cells of a tuple, in the right order, has the
  property that the node proves. A bisection keeps it (`tupOk_split`), a rejection by a vertex, by a pair or
  by the order proves it since there is no such configuration (`tupOk_core`, `tupOk_pair`), and a box proves
  it for the tuples that it contains (`tupOk_box`). `tupLoop_sound` is the induction over the nodes.
* `boxB_sound`: the claims of an accepted box enclose the inner products of the normalized vectors of its
  cells (`rho_enc`, `encM_sound`, `bxGB_sound`), the state with these claims encloses all inner products of
  the configuration (`slotInv_upd`, `extL_inv`, `extS_inv`), and `nearBN_sound` concludes.
* `placeG_sound`: the claims of the frame give coordinates of all vectors (`frame_coords`); a further line, or
  its negative, is a positive multiple of a point of a whole chart (`chart_exists`), and the lines are put
  into the order of their axes and first coordinates (`Tuple.sort`). The configuration with these signs and
  this order has the property of the tuples of the whole charts.
* `nearCandN_reindex` takes the conclusion back to the given configuration: signs and a renumbering of the
  vectors change the assignment only.
-/

public section

namespace LinePackings.Certificates.Map

open LinePackings.Certificates.CandidateCoordinates

/-! ## Tuples -/

theorem getC_setC_eq (T : Tup) (C : Cell) {a b : Nat} (h : min a 2 = min b 2) : getC (setC T a C) b = C := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> first | rfl | (exfalso; omega)

theorem getC_setC_ne (T : Tup) (C : Cell) {a b : Nat} (h : min a 2 ≠ min b 2) :
    getC (setC T a C) b = getC T b := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> first | rfl | (exfalso; omega)

theorem getC_min (T : Tup) (a : Nat) : getC T a = getC T (min a 2) := by
  rcases a with _ | _ | a
  · rfl
  · rfl
  · have e : min (a + 1 + 1) 2 = 2 := by omega
    rw [e]
    rfl

theorem dot3_vec3 (a b d a' b' d' : ℝ) : dot3 ![a, b, d] ![a', b', d'] = a * a' + b * b' + d * d' := by
  unfold dot3
  simp

theorem dot3_scale {P z ξ : Fin 3 → ℝ} {lam : ℝ} (h : ∀ i, P i = lam * z i) : dot3 ξ P = lam * dot3 z ξ := by
  unfold dot3
  rw [h 0, h 1, h 2]
  ring

theorem dot3_scale2 {P Q z w : Fin 3 → ℝ} {lam mu : ℝ} (h : ∀ i, P i = lam * z i) (h' : ∀ i, Q i = mu * w i) :
    dot3 P Q = lam * mu * dot3 z w := by
  unfold dot3
  rw [h 0, h 1, h 2, h' 0, h' 1, h' 2]
  ring

theorem dot3_smul (s s' : ℝ) (A B : Fin 3 → ℝ) :
    dot3 (fun j => s * A j) (fun j => s' * B j) = s * s' * dot3 A B := by
  unfold dot3
  ring

section Sem

variable (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (nvt k : Nat) (c : ℝ) (x : Nat → Fin 3 → ℝ)

/-- The further line `a` of the configuration `x'` is, in the coordinates `Φ`, the multiple by `lam > 0` of the
point with the coordinates `u`, `v` of the cell `C`. -/
@[expose] def LineIn (x' : Nat → Fin 3 → ℝ) (a : Nat) (C : Cell) (lam u v : ℝ) : Prop :=
  0 < lam ∧ InCellAt C u v (chartV C.ax u v) ∧ ∀ i, Φ (x' (nvt + a)) i = lam * chartV C.ax u v i

/-- The configuration `x'` consists of the vectors of `x` and of `k` further lines. -/
@[expose] def Cfg (x' : Nat → Fin 3 → ℝ) : Prop := (∀ i, i < nvt → x' i = x i) ∧ Placed nvt k c x'

/-- The further lines of `x'` lie in the cells of the tuple `T`, and their axes and first coordinates increase
with the line. -/
@[expose] def InTup (x' : Nat → Fin 3 → ℝ) (T : Tup) (lam u v : Nat → ℝ) : Prop :=
  (∀ a, a < k → LineIn Φ nvt x' a (getC T a) (lam a) (u a) (v a)) ∧
    ∀ a b, a < b → b < k →
      (getC T a).ax < (getC T b).ax ∨ ((getC T a).ax = (getC T b).ax ∧ u a ≤ u b)

/-- Every configuration with further lines in the cells of the tuple `T`, in the right order, has the
property `Q0`. -/
@[expose] def TupOk (Q0 : (Nat → Fin 3 → ℝ) → Prop) (T : Tup) : Prop :=
  ∀ (x' : Nat → Fin 3 → ℝ) (lam u v : Nat → ℝ), Cfg nvt k c x x' → InTup Φ nvt k x' T lam u v → Q0 x'

end Sem

section Nodes

variable {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} {nvt k : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ}
  {Q0 : (Nat → Fin 3 → ℝ) → Prop}

/-- A bisection: the property of both halves gives that of the tuple. -/
theorem tupOk_split (hk : k ≤ 3) {T : Tup} {a : Nat} (d : Bool)
    (h1 : TupOk Φ nvt k c x Q0 (setC T a (halfL (getC T a) d)))
    (h2 : TupOk Φ nvt k c x Q0 (setC T a (halfH (getC T a) d))) : TupOk Φ nvt k c x Q0 T := by
  intro x' lam u v hC hT
  obtain ⟨hlines, hord⟩ := hT
  -- the tuple with another cell of the same axis for the line `a`, in which that line lies
  have key : ∀ H : Cell, H.ax = (getC T a).ax →
      (∀ b, b < k → min a 2 = b → InCellAt H (u b) (v b) (chartV H.ax (u b) (v b))) →
      InTup Φ nvt k x' (setC T a H) lam u v := by
    intro H hax hin
    have hcell : ∀ b, b < k → (getC (setC T a H) b).ax = (getC T b).ax := by
      intro b hb
      have hb2 : min b 2 = b := by omega
      by_cases hm : min a 2 = min b 2
      · rw [getC_setC_eq T H hm, hax, getC_min T a, hm, hb2]
      · rw [getC_setC_ne T H hm]
    refine ⟨fun b hb => ?_, fun b b' hbb hb' => ?_⟩
    · have hb2 : min b 2 = b := by omega
      by_cases hm : min a 2 = min b 2
      · obtain ⟨hl, -, hΦe⟩ := hlines b hb
        have e : H.ax = (getC T b).ax := by rw [hax, getC_min T a, hm, hb2]
        rw [getC_setC_eq T H hm]
        refine ⟨hl, hin b hb (by omega), ?_⟩
        rw [e]
        exact hΦe
      · rw [getC_setC_ne T H hm]
        exact hlines b hb
    · rw [hcell b (by omega), hcell b' hb']
      exact hord b b' hbb hb'
  by_cases hm : min a 2 < k
  · obtain ⟨-, hin, -⟩ := hlines (min a 2) hm
    rw [← getC_min T a] at hin
    rcases half_cover d hin with hL | hH
    · refine h1 x' lam u v hC (key _ (halfL_ax _ d) (fun b _ e => ?_))
      subst e
      rw [halfL_ax]
      exact hL
    · refine h2 x' lam u v hC (key _ (halfH_ax _ d) (fun b _ e => ?_))
      subst e
      rw [halfH_ax]
      exact hH
  · exact h1 x' lam u v hC (key _ (halfL_ax _ d) (fun b hb e => absurd (by omega) hm))

/-- A cell that a vertex rejects: no further line lies in it. -/
theorem tupOk_core (hΦ : ∀ A B, dot3 A B = dot3 (Φ A) (Φ B)) {St CS CT u0 chi : Nat} {T : Tup} {a j : Nat}
    (hc0 : 0 < c) (hc : DR * c ≤ (chi : ℝ)) (hξ : V3Enc (2 * DR) (xV St CS CT u0 j) (Φ (x j)))
    (ha : a < k) (hj : j < nvt) (hb : coreRej St CS CT u0 chi (getC T a) j = true) :
    TupOk Φ nvt k c x Q0 T := by
  intro x' lam u v hC hT
  exfalso
  obtain ⟨-, hin, hΦe⟩ := hT.1 a ha
  obtain ⟨hcore, hunit, hroom, -⟩ := hC
  have h1 := coreRej_real hb hin hξ hc0.le hc
  have hu : dot3 (Φ (x' (nvt + a))) (Φ (x' (nvt + a))) = 1 := by
    rw [← hΦ]
    exact hunit a ha
  have h2 := unit_core hu hΦe h1
  have h3 := hroom a ha j hj
  rw [hcore j hj, hΦ] at h3
  linarith

/-- Two cells that reject each other, or that are in the wrong order: no two further lines lie in them. -/
theorem tupOk_pair (hΦ : ∀ A B, dot3 A B = dot3 (Φ A) (Φ B)) {chi : Nat} {T : Tup} {a b : Nat}
    (hc0 : 0 < c) (hc : DR * c ≤ (chi : ℝ)) (hab : a < b) (hbk : b < k)
    (h : bor (ordRej (getC T a) (getC T b)) (pairRej chi (getC T a) (getC T b)) = true) :
    TupOk Φ nvt k c x Q0 T := by
  intro x' lam u v hC hT
  exfalso
  obtain ⟨-, hina, hΦa⟩ := hT.1 a (by omega)
  obtain ⟨-, hinb, hΦb⟩ := hT.1 b hbk
  obtain ⟨-, hunit, -, hpair⟩ := hC
  rcases bor_true h with ho | hp
  · have ho' : bor (Nat.ble (Nat.add (getC T b).ax 1) (getC T a).ax)
        (band (Nat.beq (getC T a).ax (getC T b).ax) (Nat.ble (Nat.add (getC T b).uh 1) (getC T a).ul)) = true := ho
    rcases bor_true ho' with h1 | h2
    · have h1' : (getC T b).ax + 1 ≤ (getC T a).ax := Nat.le_of_ble_eq_true h1
      rcases hT.2 a b hab hbk with h3 | ⟨h3, -⟩ <;> omega
    · obtain ⟨e, h4⟩ := band_true h2
      have eax : (getC T a).ax = (getC T b).ax := Nat.eq_of_beq_eq_true e
      have h5 : (getC T b).uh + 1 ≤ (getC T a).ul := Nat.le_of_ble_eq_true h4
      rcases hT.2 a b hab hbk with h3 | ⟨-, h3⟩
      · omega
      · have c5 : (((getC T b).uh : Nat) : ℝ) + 1 ≤ (((getC T a).ul : Nat) : ℝ) := by exact_mod_cast h5
        have g1 := hina.1
        have g2 := hinb.2.1
        have hD := DR_pos
        have g3 := mul_le_mul_of_nonneg_left h3 hD.le
        linarith
  · have h1 := pairRej_real hp hina hinb hc0.le hc
    have hua : dot3 (Φ (x' (nvt + a))) (Φ (x' (nvt + a))) = 1 := by
      rw [← hΦ]
      exact hunit a (by omega)
    have hub : dot3 (Φ (x' (nvt + b))) (Φ (x' (nvt + b))) = 1 := by
      rw [← hΦ]
      exact hunit b hbk
    have h2 := unit_pair hua hub hΦa hΦb h1
    have h3 := hpair a b hab hbk
    rw [hΦ] at h3
    linarith

/-- A tuple in a box has the property of the box. -/
theorem tupOk_box {T : Tup} {Bc : Nat → Cell}
    (hbox : ∀ (x' : Nat → Fin 3 → ℝ) (lam u v : Nat → ℝ), Cfg nvt k c x x' →
      (∀ a, a < k → LineIn Φ nvt x' a (Bc a) (lam a) (u a) (v a)) → Q0 x')
    (hin : ∀ l, l < k → inCell (getC T l) (Bc l) = true) : TupOk Φ nvt k c x Q0 T := by
  intro x' lam u v hC hT
  refine hbox x' lam u v hC (fun a ha => ?_)
  obtain ⟨hl, hcl, hΦe⟩ := hT.1 a ha
  have hb := hin a ha
  have eax : (getC T a).ax = (Bc a).ax := Nat.eq_of_beq_eq_true (band_true hb).1
  have hcl' := inCell_mono hb hcl
  rw [eax] at hcl' hΦe
  exact ⟨hl, hcl', hΦe⟩

variable {St CS CT u0 chi BX WB nb : Nat}

/-- The test of a node that settles a tuple. -/
theorem tupLeaf_sound (hΦ : ∀ A B, dot3 A B = dot3 (Φ A) (Φ B)) (hc0 : 0 < c) (hc : DR * c ≤ (chi : ℝ))
    (hξ : ∀ j, j < nvt → V3Enc (2 * DR) (xV St CS CT u0 j) (Φ (x j)))
    (hbox : ∀ q, q < nb → ∀ (x' : Nat → Fin 3 → ℝ) (lam u v : Nat → ℝ), Cfg nvt k c x x' →
      (∀ a, a < k → LineIn Φ nvt x' a (boxCell BX WB q a) (lam a) (u a) (v a)) → Q0 x')
    {T : Tup} {b : Nat} (h : tupLeaf St CS CT u0 nvt k chi BX WB nb T b = true) : TupOk Φ nvt k c x Q0 T := by
  unfold tupLeaf at h
  cases h1 : Nat.beq (Nat.land b 3) 1 with
  | true =>
    rw [h1] at h
    obtain ⟨ha, r⟩ := band_true h
    obtain ⟨hj, hr⟩ := band_true r
    have ha' : Nat.land (Nat.shiftRight b 2) 3 + 1 ≤ k := Nat.le_of_ble_eq_true ha
    have hj' : Nat.shiftRight b 4 + 1 ≤ nvt := Nat.le_of_ble_eq_true hj
    exact tupOk_core hΦ hc0 hc (hξ _ (by omega)) (by omega) (by omega) hr
  | false =>
    rw [h1] at h
    cases h2 : Nat.beq (Nat.land b 3) 2 with
    | true =>
      rw [h2] at h
      obtain ⟨hab, r⟩ := band_true h
      obtain ⟨hbk, hr⟩ := band_true r
      have hab' : Nat.land (Nat.shiftRight b 2) 3 + 1 ≤ Nat.shiftRight b 4 := Nat.le_of_ble_eq_true hab
      have hbk' : Nat.shiftRight b 4 + 1 ≤ k := Nat.le_of_ble_eq_true hbk
      exact tupOk_pair hΦ hc0 hc (by omega) (by omega) hr
    | false =>
      rw [h2] at h
      obtain ⟨hq, hall⟩ := band_true h
      have hq' : Nat.shiftRight b 2 + 1 ≤ nb := Nat.le_of_ble_eq_true hq
      exact tupOk_box (hbox _ (by omega)) (allLt_true hall)

/-- One node: the tuple at the top of the stack and the rest of the stack have the property if all tuples of
the stack after the node have it. -/
theorem tupStep_sound (hΦ : ∀ A B, dot3 A B = dot3 (Φ A) (Φ B)) (hk : k ≤ 3) (hc0 : 0 < c)
    (hc : DR * c ≤ (chi : ℝ)) (hξ : ∀ j, j < nvt → V3Enc (2 * DR) (xV St CS CT u0 j) (Φ (x j)))
    (hbox : ∀ q, q < nb → ∀ (x' : Nat → Fin 3 → ℝ) (lam u v : Nat → ℝ), Cfg nvt k c x x' →
      (∀ a, a < k → LineIn Φ nvt x' a (boxCell BX WB q a) (lam a) (u a) (v a)) → Q0 x')
    {go : List Tup → Bool} (hgo : ∀ st, go st = true → ∀ T' ∈ st, TupOk Φ nvt k c x Q0 T')
    {T : Tup} {rest : List Tup} {b : Nat}
    (h : tupStep St CS CT u0 nvt k chi BX WB nb go T rest b = true) :
    ∀ T' ∈ T :: rest, TupOk Φ nvt k c x Q0 T' := by
  unfold tupStep at h
  cases h0 : Nat.beq (Nat.land b 3) 0 with
  | true =>
    rw [h0] at h
    have hall := hgo _ h
    intro T' hT'
    rcases List.mem_cons.mp hT' with e | hr
    · rw [e]
      exact tupOk_split hk _ (hall _ (List.mem_cons_self ..))
        (hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · exact hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  | false =>
    rw [h0] at h
    obtain ⟨hl, hr⟩ := band_true h
    intro T' hT'
    rcases List.mem_cons.mp hT' with e | hm
    · rw [e]
      exact tupLeaf_sound hΦ hc0 hc hξ hbox hl
    · exact hgo _ hr _ hm

theorem force_eq (v : Nat) (F : Nat → Bool) : force v F = F v := rfl

theorem strmX_true {X cnt : Nat} {F : Nat → Bool} (h : strmX X cnt F = true) : ∃ X1, F X1 = true := by
  unfold strmX at h
  cases hc : Nat.beq cnt 0 with
  | false =>
    rw [hc] at h
    exact ⟨_, h⟩
  | true =>
    rw [hc] at h
    exact ⟨_, h⟩

/-- **The nodes.** If the nodes work the stack off, every tuple of the stack has the property. -/
theorem tupLoop_sound (hΦ : ∀ A B, dot3 A B = dot3 (Φ A) (Φ B)) (hk : k ≤ 3) (hc0 : 0 < c)
    (hc : DR * c ≤ (chi : ℝ)) (hξ : ∀ j, j < nvt → V3Enc (2 * DR) (xV St CS CT u0 j) (Φ (x j)))
    (hbox : ∀ q, q < nb → ∀ (x' : Nat → Fin 3 → ℝ) (lam u v : Nat → ℝ), Cfg nvt k c x x' →
      (∀ a, a < k → LineIn Φ nvt x' a (boxCell BX WB q a) (lam a) (u a) (v a)) → Q0 x') :
    ∀ (n : Nat) (stack : List Tup) (X buf cnt : Nat),
      tupLoop St CS CT u0 nvt k chi BX WB nb n stack X buf cnt = true →
      ∀ T ∈ stack, TupOk Φ nvt k c x Q0 T := by
  intro n
  induction n with
  | zero =>
    intro stack X buf cnt h T hT
    cases stack with
    | nil => exact absurd hT List.not_mem_nil
    | cons T0 rest => exact Bool.noConfusion h
  | succ n ih =>
    intro stack X buf cnt h T hT
    cases stack with
    | nil => exact absurd hT List.not_mem_nil
    | cons T0 rest =>
      have h' : tupBody St CS CT u0 nvt k chi BX WB nb (tupLoop St CS CT u0 nvt k chi BX WB nb n) T0 rest X buf
          cnt = true := h
      unfold tupBody at h'
      obtain ⟨X1, h1⟩ := strmX_true h'
      rw [force_eq, force_eq, force_eq, force_eq] at h1
      exact tupStep_sound hΦ hk hc0 hc hξ hbox (fun st hst => ih st _ _ _ hst) h1 T hT

end Nodes

/-! ## Boxes -/

theorem fld104_lt' (X off : Nat) : fld X off 104 < 2 ^ 104 := by
  have h : Nat.sub (Nat.shiftLeft 1 104) 1 < 2 ^ 104 := by decide +kernel
  exact Nat.lt_of_le_of_lt Nat.and_le_right h

/-- A range that encloses a number: its centred form. -/
theorem cenR_enc {R : Nat} {v : ℝ} (h : Enc R v) : CenEnc (2 * DR) (cenR R) v := by
  obtain ⟨h1, h2⟩ := h
  have hle : rLo R ≤ rHi R := by exact_mod_cast le_trans h1 h2
  show |2 * DR * v - (((Nat.add (rLo R) (rHi R) : Nat) : ℝ) - ((B2 : Nat) : ℝ))|
    ≤ ((Nat.sub (rHi R) (rLo R) : Nat) : ℝ)
  have e1 : ((Nat.add (rLo R) (rHi R) : Nat) : ℝ) = (rLo R : ℝ) + rHi R := by
    show ((rLo R + rHi R : Nat) : ℝ) = _
    push_cast
    ring
  have e2 : ((Nat.sub (rHi R) (rLo R) : Nat) : ℝ) = (rHi R : ℝ) - rLo R := by
    show ((rHi R - rLo R : Nat) : ℝ) = _
    rw [Nat.cast_sub hle]
  rw [B2_cast, e1, e2, abs_le]
  constructor <;> linarith

/-- The comparisons of the test `rhoB`, for real numbers. -/
theorem rhoB_real {l h M m : Nat} (h1 : Nat.ble (Nat.mul (sqN l) M) P194 = true)
    (h2 : Nat.ble P194 (Nat.mul (sqN h) m) = true) :
    (l : ℝ) ^ 2 * M ≤ DR ^ 2 * (2 * DR) ^ 2 ∧ DR ^ 2 * (2 * DR) ^ 2 ≤ (h : ℝ) ^ 2 * m := by
  have n1 : sqN l * M ≤ P194 := Nat.le_of_ble_eq_true h1
  have n2 : P194 ≤ sqN h * m := Nat.le_of_ble_eq_true h2
  have c1 : ((sqN l * M : Nat) : ℝ) ≤ ((P194 : Nat) : ℝ) := by exact_mod_cast n1
  have c2 : ((P194 : Nat) : ℝ) ≤ ((sqN h * m : Nat) : ℝ) := by exact_mod_cast n2
  have e : ((P194 : Nat) : ℝ) = DR ^ 2 * (2 * DR) ^ 2 := by unfold P194 DR; norm_num
  push_cast at c1 c2
  rw [sqN_cast, e] at c1 c2
  exact ⟨c1, c2⟩

/-- An accepted claim for `1 / |z|` on a cell: its centred form encloses the factor of a unit vector. -/
theorem rho_enc {rho : Nat} {C : Cell} {u v lam : ℝ} {z : Fin 3 → ℝ} (hb : rhoB rho C = true)
    (hz : InCellAt C u v z) (hl : 0 < lam) (h1 : lam ^ 2 * dot3 z z = 1) :
    |2 * DR * lam - ((rhoP rho : Nat) : ℝ)| ≤ ((rhoR rho : Nat) : ℝ) := by
  obtain ⟨b1, b2⟩ := band_true hb
  obtain ⟨c1, c2⟩ := rhoB_real b1 b2
  obtain ⟨hM, hm⟩ := nMax_ge hz
  have hD := DR_pos
  have hD2 : (0 : ℝ) < (2 * DR) ^ 2 := by positivity
  have hlo : ((rhoL rho : Nat) : ℝ) ≤ DR * lam := by
    apply le_of_sq_le (by positivity)
    have a1 : ((rhoL rho : Nat) : ℝ) ^ 2 * ((2 * DR) ^ 2 * dot3 z z) ≤ DR ^ 2 * (2 * DR) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hM (sq_nonneg _)) c1
    have a2 : ((rhoL rho : Nat) : ℝ) ^ 2 * dot3 z z ≤ DR ^ 2 := by
      have e : ((rhoL rho : Nat) : ℝ) ^ 2 * ((2 * DR) ^ 2 * dot3 z z)
          = (2 * DR) ^ 2 * (((rhoL rho : Nat) : ℝ) ^ 2 * dot3 z z) := by ring
      have e' : DR ^ 2 * (2 * DR) ^ 2 = (2 * DR) ^ 2 * DR ^ 2 := by ring
      rw [e, e'] at a1
      exact le_of_mul_le_mul_left a1 hD2
    have a3 := mul_le_mul_of_nonneg_left a2 (sq_nonneg lam)
    have e3 : lam ^ 2 * (((rhoL rho : Nat) : ℝ) ^ 2 * dot3 z z)
        = ((rhoL rho : Nat) : ℝ) ^ 2 * (lam ^ 2 * dot3 z z) := by ring
    rw [e3, h1] at a3
    nlinarith
  have hhi : DR * lam ≤ ((rhoH rho : Nat) : ℝ) := by
    apply le_of_sq_le (Nat.cast_nonneg _)
    have a1 : DR ^ 2 * (2 * DR) ^ 2 ≤ ((rhoH rho : Nat) : ℝ) ^ 2 * ((2 * DR) ^ 2 * dot3 z z) :=
      le_trans c2 (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    have a2 : DR ^ 2 ≤ ((rhoH rho : Nat) : ℝ) ^ 2 * dot3 z z := by
      have e : ((rhoH rho : Nat) : ℝ) ^ 2 * ((2 * DR) ^ 2 * dot3 z z)
          = (2 * DR) ^ 2 * (((rhoH rho : Nat) : ℝ) ^ 2 * dot3 z z) := by ring
      have e' : DR ^ 2 * (2 * DR) ^ 2 = (2 * DR) ^ 2 * DR ^ 2 := by ring
      rw [e, e'] at a1
      exact le_of_mul_le_mul_left a1 hD2
    have a3 := mul_le_mul_of_nonneg_left a2 (sq_nonneg lam)
    have e3 : lam ^ 2 * (((rhoH rho : Nat) : ℝ) ^ 2 * dot3 z z)
        = ((rhoH rho : Nat) : ℝ) ^ 2 * (lam ^ 2 * dot3 z z) := by ring
    rw [e3, h1] at a3
    nlinarith
  have hle : rhoL rho ≤ rhoH rho := by exact_mod_cast le_trans hlo hhi
  have eP : ((rhoP rho : Nat) : ℝ) = (rhoL rho : ℝ) + rhoH rho := by
    show ((rhoL rho + rhoH rho : Nat) : ℝ) = _
    push_cast
    ring
  have eR : ((rhoR rho : Nat) : ℝ) = (rhoH rho : ℝ) - rhoL rho := by
    show ((rhoH rho - rhoL rho : Nat) : ℝ) = _
    rw [Nat.cast_sub hle]
  rw [eP, eR, abs_le]
  constructor <;> linarith

/-- The centred form of the product of two factors. -/
theorem rho_mul {a b ra rb : Nat} {la lb : ℝ} (ha : |2 * DR * la - (a : ℝ)| ≤ (ra : ℝ))
    (hb : |2 * DR * lb - (b : ℝ)| ≤ (rb : ℝ)) :
    |2 * DR * (2 * DR) * (la * lb) - ((Nat.mul a b : Nat) : ℝ)|
      ≤ ((Nat.add (Nat.add (Nat.mul a rb) (Nat.mul b ra)) (Nat.mul ra rb) : Nat) : ℝ) := by
  have h := abs_mul_sub_le ha hb
  have e1 : ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * b := by
    show ((a * b : Nat) : ℝ) = _
    push_cast
    ring
  have e2 : ((Nat.add (Nat.add (Nat.mul a rb) (Nat.mul b ra)) (Nat.mul ra rb) : Nat) : ℝ)
      = |(a : ℝ)| * rb + |(b : ℝ)| * ra + (ra : ℝ) * rb := by
    show ((a * rb + b * ra + ra * rb : Nat) : ℝ) = _
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg a), abs_of_nonneg (Nat.cast_nonneg b)]
  have e3 : 2 * DR * (2 * DR) * (la * lb) = 2 * DR * la * (2 * DR * lb) := by ring
  rw [e1, e2, e3]
  exact h

/-- An accepted claim for the product of a number with a centred form at the scale `S1` and a positive
number with a centred form at the scale `S2`, where `2^48 sc = S1 S2`. -/
theorem encM_sound {C P N R rP rR sc : Nat} {S1 S2 y ρ : ℝ} (hb : encM C P N R rP rR sc = true)
    (hy : |S1 * y - ((P : ℝ) - (N : ℝ))| ≤ (R : ℝ)) (hρ : |S2 * ρ - (rP : ℝ)| ≤ (rR : ℝ))
    (hsc : (sc : ℝ) * DR = S1 * S2) (hsc0 : 0 < (sc : ℝ)) : Enc C (ρ * y) := by
  obtain ⟨b1, b2⟩ := band_true hb
  have n1 : rLo C * sc + rP * N + (absD P N * rR + rP * R + rR * R) ≤ rP * P + B1 * sc :=
    Nat.le_of_ble_eq_true b1
  have n2 : rP * P + (absD P N * rR + rP * R + rR * R) + B1 * sc ≤ rHi C * sc + rP * N :=
    Nat.le_of_ble_eq_true b2
  have c1 : ((rLo C * sc + rP * N + (absD P N * rR + rP * R + rR * R) : Nat) : ℝ)
      ≤ ((rP * P + B1 * sc : Nat) : ℝ) := by exact_mod_cast n1
  have c2 : ((rP * P + (absD P N * rR + rP * R + rR * R) + B1 * sc : Nat) : ℝ)
      ≤ ((rHi C * sc + rP * N : Nat) : ℝ) := by exact_mod_cast n2
  push_cast at c1 c2
  rw [absD_cast, B1_cast] at c1 c2
  have h := abs_mul_sub_le hρ hy
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) rP)] at h
  have e : S2 * ρ * (S1 * y) = (sc : ℝ) * (DR * (ρ * y)) := by
    have : S2 * ρ * (S1 * y) = S1 * S2 * (ρ * y) := by ring
    rw [this, ← hsc]
    ring
  rw [e] at h
  obtain ⟨g1, g2⟩ := abs_le.mp h
  constructor
  · have : (rLo C : ℝ) * sc ≤ (sc : ℝ) * (DR * (ρ * y) + 2 * DR) := by linarith
    have this' : (sc : ℝ) * (rLo C : ℝ) ≤ (sc : ℝ) * (DR * (ρ * y) + 2 * DR) := by linarith
    exact le_of_mul_le_mul_left this' hsc0
  · have : (sc : ℝ) * (DR * (ρ * y) + 2 * DR) ≤ (rHi C : ℝ) * sc := by linarith
    have this' : (sc : ℝ) * (DR * (ρ * y) + 2 * DR) ≤ (sc : ℝ) * (rHi C : ℝ) := by linarith
    exact le_of_mul_le_mul_left this' hsc0

/-- The slots of the state `S` enclose the inner products of the vectors `x'` for the pairs with `V`. -/
@[expose] def SlotInv (x' : Nat → Fin 3 → ℝ) (V : Nat → Nat → Prop) (S : Nat) : Prop :=
  ∀ p q, V p q → Enc (slot S p q) (dot3 (x' p) (x' q))

theorem slotInv_upd {x' : Nat → Fin 3 → ℝ} {V V' : Nat → Nat → Prop} {S p0 q0 C : Nat} (hp : p0 < 16)
    (hq : q0 < 16) (hC : C < 2 ^ 104) (hI : SlotInv x' V S) (hE : Enc C (dot3 (x' p0) (x' q0)))
    (hV : ∀ p q, V' p q → q < 16 ∧ (V p q ∨ (p = p0 ∧ q = q0) ∨ (p = q0 ∧ q = p0))) :
    SlotInv x' V' (upd2 S (16 * p0 + q0) C) := by
  intro p q hpq
  obtain ⟨hq16, hcase⟩ := hV p q hpq
  rw [slot_upd2 hp hq hC hq16]
  split
  · rename_i hc
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact hE
    · rw [e1, e2, dot3_comm]
      exact hE
  · rename_i hc
    rcases hcase with h | h | h
    · exact hI p q h
    · exact absurd (Or.inl h) hc
    · exact absurd (Or.inr h) hc

section Box

variable {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} {nvt k : Nat} {c : ℝ} {x x' : Nat → Fin 3 → ℝ}
  {St CS CT u0 B : Nat} {lam u v : Nat → ℝ}

/-- An accepted claim of a box encloses the inner product of its pair of vectors. -/
theorem bxGB_sound (hΦ : ∀ A B', dot3 A B' = dot3 (Φ A) (Φ B'))
    (hξ : ∀ j, j < nvt → V3Enc (2 * DR) (xV St CS CT u0 j) (Φ (x j))) (hcore : ∀ i, i < nvt → x' i = x i)
    (hunit : ∀ a, a < k → dot3 (x' (nvt + a)) (x' (nvt + a)) = 1)
    (hL : ∀ a, a < k → LineIn Φ nvt x' a (bxCell B a) (lam a) (u a) (v a))
    (hρ : ∀ a, a < k → rhoB (bxRho B a) (bxCell B a) = true) {p a : Nat} (ha : a < k) (hp : p < nvt + a)
    (hb : bxGB St CS CT u0 nvt B p a = true) : Enc (bxG B nvt p a) (dot3 (x' p) (x' (nvt + a))) := by
  have hD := DR_pos
  -- the factor of a line
  have hfac : ∀ a', a' < k → lam a' ^ 2 * dot3 (chartV (bxCell B a').ax (u a') (v a'))
      (chartV (bxCell B a').ax (u a') (v a')) = 1 := by
    intro a' ha'
    obtain ⟨-, -, hΦe⟩ := hL a' ha'
    have h1 := hunit a' ha'
    rw [hΦ, dot3_scale2 hΦe hΦe] at h1
    linarith
  have hrho : ∀ a', a' < k → |2 * DR * lam a' - ((rhoP (bxRho B a') : Nat) : ℝ)|
      ≤ ((rhoR (bxRho B a') : Nat) : ℝ) := by
    intro a' ha'
    obtain ⟨hl, hin, -⟩ := hL a' ha'
    exact rho_enc (hρ a' ha') hin hl (hfac a' ha')
  obtain ⟨hla, hina, hΦa⟩ := hL a ha
  unfold bxGB at hb
  unfold bxG
  cases hle : Nat.ble nvt p with
  | false =>
    rw [hle] at hb
    have hpn : p < nvt := by
      by_contra hneg
      have : Nat.ble nvt p = true := Nat.ble_eq_true_of_le (by omega)
      rw [this] at hle
      exact Bool.noConfusion hle
    have hb' : encM (bxCl B a p) (dotP (zV (bxCell B a)) (xV St CS CT u0 p))
        (dotN (zV (bxCell B a)) (xV St CS CT u0 p)) (dotR (zV (bxCell B a)) (xV St CS CT u0 p))
        (rhoP (bxRho B a)) (rhoR (bxRho B a)) P99 = true := hb
    have hd := dot_cen (zV_enc hina) (hξ p hpn)
    have hsc : ((P99 : Nat) : ℝ) * DR = 2 * DR * (2 * DR) * (2 * DR) := by unfold P99 DR; norm_num
    have hsc0 : (0 : ℝ) < ((P99 : Nat) : ℝ) := by unfold P99; norm_num
    have key := encM_sound hb' hd (hrho a ha) hsc hsc0
    have e : dot3 (x' p) (x' (nvt + a))
        = lam a * dot3 (chartV (bxCell B a).ax (u a) (v a)) (Φ (x p)) := by
      rw [hcore p hpn, hΦ, dot3_scale hΦa]
    rw [e]
    exact key
  | true =>
    rw [hle] at hb
    have hpn : nvt ≤ p := Nat.le_of_ble_eq_true hle
    have ha' : p - nvt < k := by omega
    obtain ⟨hlb, hinb, hΦb⟩ := hL (p - nvt) ha'
    have hb' : encM (bxPp B (Nat.sub p nvt) a)
        (dotP (zV (bxCell B (Nat.sub p nvt))) (zV (bxCell B a)))
        (dotN (zV (bxCell B (Nat.sub p nvt))) (zV (bxCell B a)))
        (dotR (zV (bxCell B (Nat.sub p nvt))) (zV (bxCell B a)))
        (Nat.mul (rhoP (bxRho B (Nat.sub p nvt))) (rhoP (bxRho B a)))
        (Nat.add (Nat.add (Nat.mul (rhoP (bxRho B (Nat.sub p nvt))) (rhoR (bxRho B a)))
          (Nat.mul (rhoP (bxRho B a)) (rhoR (bxRho B (Nat.sub p nvt)))))
          (Nat.mul (rhoR (bxRho B (Nat.sub p nvt))) (rhoR (bxRho B a)))) P148 = true := hb
    have hd := dot_cen (zV_enc hinb) (zV_enc hina)
    have hr := rho_mul (hrho (p - nvt) ha') (hrho a ha)
    have hsc : ((P148 : Nat) : ℝ) * DR = 2 * DR * (2 * DR) * (2 * DR * (2 * DR)) := by
      unfold P148 DR; norm_num
    have hsc0 : (0 : ℝ) < ((P148 : Nat) : ℝ) := by unfold P148; norm_num
    have key := encM_sound hb' hd hr hsc hsc0
    have e : dot3 (x' p) (x' (nvt + a))
        = lam (p - nvt) * lam a * dot3 (chartV (bxCell B (p - nvt)).ax (u (p - nvt)) (v (p - nvt)))
          (chartV (bxCell B a).ax (u a) (v a)) := by
      have ep : p = nvt + (p - nvt) := by omega
      rw [hΦ]
      nth_rewrite 1 [ep]
      exact dot3_scale2 hΦb hΦa
    rw [e]
    exact key

/-- The state with the claims of a box for one more line encloses the inner products with this line. -/
theorem extL_inv (hk : nvt + k ≤ 12) {a : Nat} (ha : a < k)
    (hunit : dot3 (x' (nvt + a)) (x' (nvt + a)) = 1)
    (hcl : ∀ p, p < nvt + a → Enc (bxG B nvt p a) (dot3 (x' p) (x' (nvt + a)))) {S : Nat}
    (hI : SlotInv x' (fun p q => p < nvt + a ∧ q < nvt + a) S) :
    ∀ m, m ≤ nvt + a →
      SlotInv x' (fun p q => (p < nvt + a ∧ q < nvt + a) ∨ (p = nvt + a ∧ q = nvt + a)
        ∨ (p < m ∧ q = nvt + a) ∨ (q < m ∧ p = nvt + a)) (extL B nvt a m S) := by
  intro m
  induction m with
  | zero =>
    intro _
    have e : extL B nvt a 0 S = upd2 S (16 * (nvt + a) + (nvt + a)) ONE2 := by
      show upd2 S (Nat.mul 17 (Nat.add nvt a)) ONE2 = _
      have : Nat.mul 17 (Nat.add nvt a) = 16 * (nvt + a) + (nvt + a) := by
        show 17 * (nvt + a) = _
        omega
      rw [this]
    rw [e]
    refine slotInv_upd (by omega) (by omega) ONE2_lt hI (by rw [hunit]; exact enc_one) ?_
    intro p q h
    rcases h with h | h | h | h
    · exact ⟨by omega, Or.inl h⟩
    · exact ⟨by omega, Or.inr (Or.inl h)⟩
    · omega
    · omega
  | succ m ih =>
    intro hm
    have e : extL B nvt a (m + 1) S = upd2 (extL B nvt a m S) (16 * m + (nvt + a)) (bxG B nvt m a) := rfl
    rw [e]
    have hC : bxG B nvt m a < 2 ^ 104 := by
      unfold bxG
      cases Nat.ble nvt m
      · exact fld104_lt' _ _
      · exact fld104_lt' _ _
    refine slotInv_upd (by omega) (by omega) hC (ih (by omega)) (hcl m (by omega)) ?_
    intro p q h
    rcases h with h | h | h | h
    · exact ⟨by omega, Or.inl (Or.inl h)⟩
    · exact ⟨by omega, Or.inl (Or.inr (Or.inl h))⟩
    · refine ⟨by omega, ?_⟩
      by_cases hpm : p = m
      · exact Or.inr (Or.inl ⟨hpm, h.2⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
    · refine ⟨by omega, ?_⟩
      by_cases hqm : q = m
      · exact Or.inr (Or.inr ⟨h.2, hqm⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by omega, h.2⟩)))

/-- The state with the claims of a box encloses all inner products of the configuration. -/
theorem extS_inv (hk : nvt + k ≤ 12) (hunit : ∀ a, a < k → dot3 (x' (nvt + a)) (x' (nvt + a)) = 1)
    (hcl : ∀ a, a < k → ∀ p, p < nvt + a → Enc (bxG B nvt p a) (dot3 (x' p) (x' (nvt + a))))
    (hI : SlotInv x' (fun p q => p < nvt ∧ q < nvt) St) :
    ∀ k', k' ≤ k → SlotInv x' (fun p q => p < nvt + k' ∧ q < nvt + k') (extS B nvt k' St) := by
  intro k'
  induction k' with
  | zero =>
    intro _
    exact hI
  | succ a ih =>
    intro ha
    have e : extS B nvt (a + 1) St = extL B nvt a (nvt + a) (extS B nvt a St) := rfl
    rw [e]
    have h := extL_inv hk (by omega) (hunit a (by omega)) (hcl a (by omega)) (ih (by omega)) (nvt + a)
      (le_refl _)
    intro p q hpq
    refine h p q ?_
    by_cases hp : p < nvt + a
    · by_cases hq : q < nvt + a
      · exact Or.inl ⟨hp, hq⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hp, by omega⟩))
    · by_cases hq : q < nvt + a
      · exact Or.inr (Or.inr (Or.inr ⟨hq, by omega⟩))
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- **Soundness of a box.** A configuration with further lines in the cells of an accepted box lies near the
candidate. -/
theorem boxB_sound {nd : NearData} {Xc : Nat → Nat → ℝ} (hXc : NearEnc nd Xc)
    (hΦ : ∀ A B', dot3 A B' = dot3 (Φ A) (Φ B'))
    (hξ : ∀ j, j < nvt → V3Enc (2 * DR) (xV St CS CT u0 j) (Φ (x j))) (hk : nvt + k ≤ 12)
    (hx : ∀ i, i < nvt → dot3 (x i) (x i) = 1)
    (hI : ∀ p q, p < nvt → q < nvt → Enc (slot St p q) (dot3 (x p) (x q)))
    (hb : boxB nd St CS CT u0 nvt k B = true) (hC : Cfg nvt k c x x')
    (hL : ∀ a, a < k → LineIn Φ nvt x' a (bxCell B a) (lam a) (u a) (v a)) :
    NearCandN (nvt + k) nd.n Xc (1 / (nd.E : ℝ)) x' (asg nd.n (Nat.shiftRight B 4974)) := by
  obtain ⟨hall, hnear⟩ := band_true hb
  obtain ⟨hcore, hunit, -, -⟩ := hC
  have hρ : ∀ a, a < k → rhoB (bxRho B a) (bxCell B a) = true := fun a ha =>
    (band_true (allLt_true hall a ha)).1
  have hcl : ∀ a, a < k → ∀ p, p < nvt + a → Enc (bxG B nvt p a) (dot3 (x' p) (x' (nvt + a))) := by
    intro a ha p hp
    have h1 := (band_true (allLt_true hall a ha)).2
    have h2 : bxGB St CS CT u0 nvt B p a = true := allLt_true h1 p hp
    exact bxGB_sound hΦ hξ hcore hunit hL hρ ha hp h2
  have hI0 : SlotInv x' (fun p q => p < nvt ∧ q < nvt) St := by
    intro p q h
    rw [hcore p h.1, hcore q h.2]
    exact hI p q h.1 h.2
  have hinv := extS_inv hk hunit hcl hI0 k (le_refl _)
  refine nearBN_sound (x := x') ?_ (fun p q hp hq => hinv p q ⟨hp, hq⟩) hXc hnear
  intro i hi
  by_cases h : i < nvt
  · rw [hcore i h]
    exact hx i h
  · have e : i = nvt + (i - nvt) := by omega
    rw [e]
    exact hunit _ (by omega)

end Box

/-! ## The tuples of the whole charts -/

/-- The tuple of the whole charts of the axes `ax a`, for `k` lines. -/
@[expose] noncomputable def mkRoot (ax : Nat → Nat) : Nat → Tup
  | 0 => ⟨zeroC, zeroC, zeroC⟩
  | a + 1 => setC (mkRoot ax a) a (rootC (ax a))

theorem mem_expand {a : Nat} {L : List Tup} {T : Tup} (hT : T ∈ L) {i : Nat} (hi : i < 3) :
    setC T a (rootC i) ∈ expand a L := by
  induction L with
  | nil => exact absurd hT List.not_mem_nil
  | cons T' L' ih =>
    have e : expand a (T' :: L') = setC T' a (rootC 0) :: setC T' a (rootC 1) :: setC T' a (rootC 2) ::
        expand a L' := rfl
    rw [e]
    rcases List.mem_cons.mp hT with h | h
    · rw [h]
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl | rfl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h)))

theorem mkRoot_mem {ax : Nat → Nat} (hax : ∀ a, ax a < 3) : ∀ k, mkRoot ax k ∈ roots k := by
  intro k
  induction k with
  | zero => exact List.mem_cons_self ..
  | succ a ih =>
    have e : roots (a + 1) = expand a (roots a) := rfl
    rw [e]
    exact mem_expand ih (hax a)

theorem mkRoot_get {ax : Nat → Nat} : ∀ k, k ≤ 3 → ∀ a, a < k → getC (mkRoot ax k) a = rootC (ax a) := by
  intro k
  induction k with
  | zero => intro _ a ha; omega
  | succ m ih =>
    intro hk a ha
    show getC (setC (mkRoot ax m) m (rootC (ax m))) a = _
    by_cases h : a = m
    · rw [h, getC_setC_eq _ _ rfl]
    · rw [getC_setC_ne _ _ (by omega)]
      exact ih (by omega) a (by omega)

/-! ## The assignment under signs and a renumbering -/

theorem crd_congr {g g' : Nat → Nat → ℝ} {i : Nat} (h01 : g 0 1 = g' 0 1) (h02 : g 0 2 = g' 0 2)
    (h12 : g 1 2 = g' 1 2) (hi0 : g i 0 = g' i 0) (hi1 : g i 1 = g' i 1) (hi2 : g i 2 = g' i 2) (j : Nat) :
    crd g i j = crd g' i j := by
  unfold crd frT frE frK
  rw [h01, h02, h12, hi0, hi1, hi2]

/-- A configuration whose vectors are, up to signs and a renumbering, those of another one: if it lies near
the candidate, so does the other one, with another assignment. -/
theorem nearCandN_reindex {m n : Nat} {Xc : Nat → Nat → ℝ} {e : ℝ} {x x'' : Nat → Fin 3 → ℝ}
    {a : List (Nat × Bool)} (hn : 3 ≤ n) {ρ : Nat → Nat} {ε : Nat → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hρ : ∀ i, i < m → ρ i < m) (hinj : ∀ i j, i < m → j < m → ρ i = ρ j → i = j)
    (hx : ∀ i, i < m → x'' i = fun j => ε i * x (ρ i) j) (h : NearCandN m n Xc e x'' a) :
    ∃ a', NearCandN m n Xc e x a' := by
  obtain ⟨h1, h2, h3⟩ := h
  let a' : List (Nat × Bool) :=
    (List.range n).map fun i => (ρ (aV a i), decide (aS a i * ε (aV a i) = 1))
  have hget : ∀ i, i < n → a'.getD i (0, true) = (ρ (aV a i), decide (aS a i * ε (aV a i) = 1)) := by
    intro i hi
    simp [a', List.getD_eq_getElem?_getD, hi]
  have hV : ∀ i, i < n → aV a' i = ρ (aV a i) := by
    intro i hi
    show (a'.getD i (0, true)).1 = _
    rw [hget i hi]
  have hS : ∀ i, i < n → aS a' i = aS a i * ε (aV a i) := by
    intro i hi
    have hs : aS a i = 1 ∨ aS a i = -1 := by
      unfold aS
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    show (if (a'.getD i (0, true)).2 = true then (1 : ℝ) else -1) = _
    rw [hget i hi]
    rcases hs with hs | hs <;> rcases hε (aV a i) with he | he <;> rw [hs, he] <;> norm_num
  have hG : ∀ p q, p < n → q < n → aGram x a' p q = aGram x'' a p q := by
    intro p q hp hq
    unfold aGram
    rw [hV p hp, hV q hq, hS p hp, hS q hq, hx _ (h1 p hp), hx _ (h1 q hq), dot3_smul]
    ring
  refine ⟨a', fun i hi => ?_, fun i j hji hi => ?_, fun i hi j hj => ?_⟩
  · rw [hV i hi]
    exact hρ _ (h1 i hi)
  · rw [hV i hi, hV j (by omega)]
    intro heq
    exact h2 i j hji hi (hinj _ _ (h1 i hi) (h1 j (by omega)) heq)
  · rw [crd_congr (hG 0 1 (by omega) (by omega)) (hG 0 2 (by omega) (by omega))
      (hG 1 2 (by omega) (by omega)) (hG i 0 hi (by omega)) (hG i 1 hi (by omega)) (hG i 2 hi (by omega)) j]
    exact h3 i hi j hj

/-! ## The test of a state -/

/-- **Soundness of the test of a state.** For a state that satisfies the invariant and passes the test, with
a test of boxes whose boxes have the property `Q0`: every configuration with further lines has the property
`Q0` after a change of signs and of the order of the further lines. -/
theorem placeG_sound {bx : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool} {WB N t chi St X : Nat} {c : ℝ}
    {x : Nat → Fin 3 → ℝ} {Q0 : (Nat → Fin 3 → ℝ) → Prop} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1)
    (hI : SInv t (gmat x) St) (hc0 : 0 < c) (hc : DR * c ≤ (chi : ℝ))
    (hbx : ∀ (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (CS CT u0 B : Nat), (∀ A B', dot3 A B' = dot3 (Φ A) (Φ B')) →
      (∀ j, j < nv t → V3Enc (2 * DR) (xV St CS CT u0 j) (Φ (x j))) → nv t + (N - nv t) ≤ 12 →
      bx St CS CT u0 (nv t) (N - nv t) B = true →
      ∀ (x' : Nat → Fin 3 → ℝ) (lam u v : Nat → ℝ), Cfg (nv t) (N - nv t) c x x' →
        (∀ a, a < N - nv t → LineIn Φ (nv t) x' a (bxCell B a) (lam a) (u a) (v a)) → Q0 x')
    (h : placeG bx WB N t chi St X = true) {x' : Nat → Fin 3 → ℝ} (hC : Cfg (nv t) (N - nv t) c x x') :
    ∃ (s : Nat → ℝ) (σ : Nat → Nat), (∀ a, s a = 1 ∨ s a = -1) ∧ (∀ a, a < N - nv t → σ a < N - nv t) ∧
      (∀ a b, a < N - nv t → b < N - nv t → σ a = σ b → a = b) ∧
      Q0 (fun i => if i < nv t then x' i else fun j => s (i - nv t) * x' (nv t + σ (i - nv t)) j) := by
  have hq104 := fld104_lt' X 12
  have hh104 := fld104_lt' X 116
  have hH104 := fld104_lt' X 220
  have h' : placeH bx WB (nv t) (N - nv t) chi St (Nat.land X 15) (fld X 4 4) (fld X 8 4) (fld X 12 104)
      (fld X 116 104) (fld X 220 104) (fld X 324 1248) (fld X 1572 1248) (fld X 2820 6)
      (fld X 2826 (Nat.mul WB (fld X 2820 6))) (fld X (Nat.add 2826 (Nat.mul WB (fld X 2820 6))) 24)
      (Nat.shiftRight X (Nat.add 2850 (Nat.mul WB (fld X 2820 6)))) = true := h
  generalize Nat.land X 15 = u0 at h'
  generalize fld X 4 4 = u1 at h'
  generalize fld X 8 4 = u2 at h'
  generalize fld X 12 104 = q at h' hq104
  generalize fld X 116 104 = hh at h' hh104
  generalize fld X 220 104 = H at h' hH104
  generalize fld X 324 1248 = CS at h'
  generalize fld X 1572 1248 = CT at h'
  generalize fld X (Nat.add 2826 (Nat.mul WB (fld X 2820 6))) 24 = nn at h'
  generalize Nat.shiftRight X (Nat.add 2850 (Nat.mul WB (fld X 2820 6))) = Y at h'
  generalize fld X 2826 (Nat.mul WB (fld X 2820 6)) = BX at h'
  generalize fld X 2820 6 = nb at h'
  generalize hkdef : N - nv t = k at h' hC hbx ⊢
  unfold placeH at h'
  obtain ⟨hk3, r1⟩ := band_true h'
  obtain ⟨hk12, r2⟩ := band_true r1
  obtain ⟨hu0, r3⟩ := band_true r2
  obtain ⟨hu1, r4⟩ := band_true r3
  obtain ⟨hu2, r5⟩ := band_true r4
  obtain ⟨hfr, r6⟩ := band_true r5
  obtain ⟨hvert, r7⟩ := band_true r6
  obtain ⟨hboxes, hloop⟩ := band_true r7
  have hk3' : k ≤ 3 := Nat.le_of_ble_eq_true hk3
  have hk12' : nv t + k ≤ 12 := Nat.le_of_ble_eq_true hk12
  have hu0' : u0 < nv t := by
    have : u0 + 1 ≤ nv t := Nat.le_of_ble_eq_true hu0
    omega
  have hu1' : u1 < nv t := by
    have : u1 + 1 ≤ nv t := Nat.le_of_ble_eq_true hu1
    omega
  have hu2' : u2 < nv t := by
    have : u2 + 1 ≤ nv t := Nat.le_of_ble_eq_true hu2
    omega
  have hI' : ∀ p q, p < nv t → q < nv t → Enc (slot St p q) (dot3 (x p) (x q)) := by
    intro p q hp hq
    have := hI p q hp hq
    rwa [gg_gmat hx hp] at this
  have hU := hx _ hu0'
  have hV := hx _ hu1'
  have hW := hx _ hu2'
  have hgram : 0 ≤ 1 + 2 * dot3 (x u0) (x u1) * dot3 (x u0) (x u2) * dot3 (x u1) (x u2)
      - dot3 (x u0) (x u1) ^ 2 - dot3 (x u0) (x u2) ^ 2 - dot3 (x u1) (x u2) ^ 2 := by
    have := gram3_nonneg (x u0) (x u1) (x u2)
    rw [hU, hV, hW] at this
    linarith
  obtain ⟨κ, η, θ, hκ, hκ2, hη, hθ, hθ2, eq, eh, eH⟩ := frameB_sound hfr (slot_lt _ _ _) (slot_lt _ _ _)
    hq104 hh104 hH104 (hI' _ _ hu0' hu1') (hI' _ _ hu0' hu2') (hI' _ _ hu1' hu2') hgram
  obtain ⟨σf, τf, hσ, hτ, hdot⟩ := frame_coords hU hV hW hκ hκ2 hη hθ hθ2
  -- the coordinates in the frame
  have hΦ : ∀ A B', dot3 A B' = dot3 (![dot3 A (x u0), σf A, τf A] : Fin 3 → ℝ)
      (![dot3 B' (x u0), σf B', τf B'] : Fin 3 → ℝ) := by
    intro A B'
    rw [hdot A B', dot3_vec3]
  have unit : ∀ B', dot3 B' B' = 1 → (-1 ≤ σf B' ∧ σf B' ≤ 1) ∧ (-1 ≤ τf B' ∧ τf B' ≤ 1) := by
    intro B' hB
    have h := hdot B' B'
    rw [hB] at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith [mul_self_nonneg (dot3 B' (x u0)), mul_self_nonneg (σf B'), mul_self_nonneg (τf B'),
        mul_self_nonneg (σf B' - 1), mul_self_nonneg (σf B' + 1), mul_self_nonneg (τf B' - 1),
        mul_self_nonneg (τf B' + 1)]
  have hξ : ∀ j, j < nv t → V3Enc (2 * DR) (xV St CS CT u0 j)
      (![dot3 (x j) (x u0), σf (x j), τf (x j)] : Fin 3 → ℝ) := by
    intro j hj
    obtain ⟨uσ, uτ⟩ := unit _ (hx j hj)
    obtain ⟨es, et⟩ := vertB_sound (allLt_true hvert j hj) (slot_lt _ _ _) (slot_lt _ _ _) hq104 hh104 hH104
      (slot_lt _ _ _) (fld104_lt' _ _) (fld104_lt' _ _) (hI' _ _ hu0' hu1') (hI' _ _ hu0' hu2') eq eh eH
      (hI' _ _ hj hu0') (hI' _ _ hj hu1') (hI' _ _ hj hu2') hκ hθ (hσ _) (hτ _) uσ uτ
    exact ⟨cenR_enc (hI' _ _ hj hu0'), cenR_enc es, cenR_enc et⟩
  -- the coordinates of a multiple of a vector
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hσs : ∀ (s : ℝ) (A : Fin 3 → ℝ), σf (fun j => s * A j) = s * σf A := by
    intro s A
    have h1 := hσ (fun j => s * A j)
    have h2 := hσ A
    have e1 : dot3 (fun j => s * A j) (x u1) = s * dot3 A (x u1) := by unfold dot3; ring
    have e0 : dot3 (fun j => s * A j) (x u0) = s * dot3 A (x u0) := by unfold dot3; ring
    rw [e1, e0] at h1
    have : σf (fun j => s * A j) * κ = s * σf A * κ := by rw [h1]; linear_combination (-s) * h2
    exact mul_right_cancel₀ hκ0 this
  have hτs : ∀ (s : ℝ) (A : Fin 3 → ℝ), τf (fun j => s * A j) = s * τf A := by
    intro s A
    have h1 := hτ (fun j => s * A j)
    have h2 := hτ A
    have e2 : dot3 (fun j => s * A j) (x u2) = s * dot3 A (x u2) := by unfold dot3; ring
    have e0 : dot3 (fun j => s * A j) (x u0) = s * dot3 A (x u0) := by unfold dot3; ring
    rw [e2, e0, hσs] at h1
    have : τf (fun j => s * A j) * θ = s * τf A * θ := by rw [h1]; linear_combination (-s) * h2
    exact mul_right_cancel₀ hθ0 this
  have hΦs : ∀ (s : ℝ) (A : Fin 3 → ℝ) (i : Fin 3),
      (![dot3 (fun j => s * A j) (x u0), σf (fun j => s * A j), τf (fun j => s * A j)] : Fin 3 → ℝ) i
        = s * (![dot3 A (x u0), σf A, τf A] : Fin 3 → ℝ) i := by
    intro s A i
    have e0 : dot3 (fun j => s * A j) (x u0) = s * dot3 A (x u0) := by unfold dot3; ring
    rw [hσs, hτs, e0]
    fin_cases i <;> simp
  -- the boxes and the nodes
  have hbox : ∀ q', q' < nb → ∀ (x'' : Nat → Fin 3 → ℝ) (lam u v : Nat → ℝ), Cfg (nv t) k c x x'' →
      (∀ a, a < k → LineIn (fun A => (![dot3 A (x u0), σf A, τf A] : Fin 3 → ℝ)) (nv t) x'' a
        (boxCell BX WB q' a) (lam a) (u a) (v a)) → Q0 x'' :=
    fun q' hq' => hbx _ CS CT u0 _ hΦ hξ hk12' (allLt_true hboxes q' hq')
  have hroots := tupLoop_sound (Φ := fun A => (![dot3 A (x u0), σf A, τf A] : Fin 3 → ℝ)) hΦ hk3' hc0 hc hξ
    hbox nn (roots k) Y 0 0 hloop
  -- the charts of the further lines
  obtain ⟨hcore, hunit, hroom, hpair⟩ := hC
  have hch : ∀ a, ∃ (ax : Nat) (s lam u v : ℝ), ax < 3 ∧ (s = 1 ∨ s = -1) ∧ (a < k → 0 < lam ∧ -1 ≤ u ∧
      u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 ∧ ∀ i, s * (![dot3 (x' (nv t + a)) (x u0), σf (x' (nv t + a)),
        τf (x' (nv t + a))] : Fin 3 → ℝ) i = lam * chartV ax u v i) := by
    intro a
    by_cases ha : a < k
    · have hp : dot3 (![dot3 (x' (nv t + a)) (x u0), σf (x' (nv t + a)), τf (x' (nv t + a))] : Fin 3 → ℝ)
          (![dot3 (x' (nv t + a)) (x u0), σf (x' (nv t + a)), τf (x' (nv t + a))] : Fin 3 → ℝ) = 1 := by
        rw [← hΦ]
        exact hunit a ha
      obtain ⟨ax, s, lam, u, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := chart_exists hp
      exact ⟨ax, s, lam, u, v, h1, h2, fun _ => ⟨h3, h4, h5, h6, h7, h8⟩⟩
    · exact ⟨0, 1, 0, 0, 0, by norm_num, Or.inl rfl, fun h => absurd h ha⟩
  choose ax s lam u v hax hs hch using hch
  -- the order of the lines
  let f : Fin k → ℕ ×ₗ ℝ := fun a => toLex (ax a.val, u a.val)
  let σ : Nat → Nat := fun a => if h : a < k then (Tuple.sort f ⟨a, h⟩).val else a
  have hσlt : ∀ a, a < k → σ a < k := by
    intro a ha
    simp only [σ, dite_eq_left ha]
    exact (Tuple.sort f ⟨a, ha⟩).isLt
  have hσinj : ∀ a b, a < k → b < k → σ a = σ b → a = b := by
    intro a b ha hb hab
    simp only [σ, dite_eq_left ha, dite_eq_left hb] at hab
    have := (Tuple.sort f).injective (Fin.val_injective hab)
    exact congrArg Fin.val this
  have hσmono : ∀ a b, a < b → b < k →
      ax (σ a) < ax (σ b) ∨ (ax (σ a) = ax (σ b) ∧ u (σ a) ≤ u (σ b)) := by
    intro a b hab hb
    have ha : a < k := by omega
    have hm := Tuple.monotone_sort f (show (⟨a, ha⟩ : Fin k) ≤ ⟨b, hb⟩ from Nat.le_of_lt hab)
    have hm' : toLex (ax (Tuple.sort f ⟨a, ha⟩).val, u (Tuple.sort f ⟨a, ha⟩).val)
        ≤ toLex (ax (Tuple.sort f ⟨b, hb⟩).val, u (Tuple.sort f ⟨b, hb⟩).val) := hm
    simp only [σ, dite_eq_left ha, dite_eq_left hb]
    exact Prod.Lex.toLex_le_toLex.mp hm'
  refine ⟨fun a => s (σ a), σ, fun a => hs _, hσlt, hσinj, ?_⟩
  -- the configuration with the signs and the order
  have hx2 : ∀ a, (fun i => if i < nv t then x' i else fun j => s (σ (i - nv t)) * x' (nv t + σ (i - nv t)) j)
      (nv t + a) = fun j => s (σ a) * x' (nv t + σ a) j := by
    intro a
    have e : nv t + a - nv t = a := by omega
    simp only [ite_eq_right (show ¬ nv t + a < nv t by omega), e]
  have hx1 : ∀ i, i < nv t →
      (fun i => if i < nv t then x' i else fun j => s (σ (i - nv t)) * x' (nv t + σ (i - nv t)) j) i = x' i := by
    intro i hi
    simp only [ite_eq_left hi]
  have hs2 : ∀ a, s a * s a = 1 := by
    intro a
    rcases hs a with h | h <;> rw [h] <;> norm_num
  have habs : ∀ a (r : ℝ), |s a * r| = |r| := by
    intro a r
    rcases hs a with h | h <;> rw [h] <;> simp
  refine hroots (mkRoot (fun a => ax (σ a)) k) (mkRoot_mem (fun a => hax _) k) _ (fun a => lam (σ a))
    (fun a => u (σ a)) (fun a => v (σ a)) ⟨fun i hi => ?_, fun a ha => ?_, fun a ha i hi => ?_,
      fun a b hab hb => ?_⟩ ⟨fun a ha => ?_, fun a b hab hb => ?_⟩
  · rw [hx1 i hi]
    exact hcore i hi
  · rw [hx2 a, dot3_smul, hs2, one_mul]
    exact hunit _ (hσlt a ha)
  · rw [hx2 a, hx1 i hi]
    have e : dot3 (fun j => s (σ a) * x' (nv t + σ a) j) (x' i) = s (σ a) * dot3 (x' (nv t + σ a)) (x' i) := by
      unfold dot3
      ring
    rw [e, habs]
    exact hroom _ (hσlt a ha) i hi
  · rw [hx2 a, hx2 b, dot3_smul, mul_assoc, habs, habs]
    have ha : a < k := by omega
    have hne : σ a ≠ σ b := fun e => by
      have := hσinj a b ha hb e
      omega
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact hpair _ _ h1 (hσlt b hb)
    · rw [dot3_comm]
      exact hpair _ _ h1 (hσlt a ha)
  · rw [mkRoot_get k hk3' a ha]
    obtain ⟨h3, h4, h5, h6, h7, h8⟩ := hch (σ a) (hσlt a ha)
    refine ⟨h3, rootC_in h4 h5 h6 h7, fun i => ?_⟩
    show (![dot3 _ (x u0), σf _, τf _] : Fin 3 → ℝ) i = _
    rw [hx2 a, hΦs]
    exact h8 i
  · rw [mkRoot_get k hk3' a (by omega), mkRoot_get k hk3' b hb]
    exact hσmono a b hab hb

/-! ## The tests of a map -/

/-- **Soundness of the test without boxes.** If the test accepts a hint for the map `t`, then no
configuration of unit vectors of `ℝ³` whose determinants have the signs that the map prescribes and whose
inner products satisfy the system of `t` with the range `P` of the coherence has further lines up to the
number `N`. -/
theorem gramQXB_sound {N : Nat} {P : GPar} {t h : Nat} (hb : gramQXB N P t h = true) : GramNoPlace P N t := by
  intro c x hx hR hS hPl
  refine gramOG_sound (Q := False) (plain := plainQ noBox 0 N t) ?_ hb hR hS
  intro L mo fs hO hF hnv hwf clo chi St m X hc1 h35 h1 h2 hchi hle hI hp
  have hp' : (Bool.rec (motive := fun _ => Bool)
      (vfold true L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (vfin (placeG noBox 0 N t chi) L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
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
    obtain ⟨s, σ, -, -, -, hQ⟩ := placeG_sound (Q0 := fun _ => False) hx hI' hc0 h2
      (fun Φ CS CT u0 B _ _ _ hbx => Bool.noConfusion hbx) hfin (x' := x) ⟨fun i _ => rfl, hPl⟩
    exact hQ

/-- **Soundness of the test with boxes near a candidate.** If the test accepts a hint for the map `t` and its
data enclose the coordinates `Xc` of a candidate, then every configuration of unit vectors of `ℝ³` whose
determinants have the signs that the map prescribes and whose inner products satisfy the system of `t`,
together with further lines up to the number `N`, lies near the candidate, with the tolerance `1 / E`. -/
theorem gramQB_sound {nd : NearData} {N : Nat} {P : GPar} {t h : Nat} {Xc : Nat → Nat → ℝ}
    (hXc : NearEnc nd Xc) (hb : gramQB nd N P t h = true) : GramPlace P N t nd.n Xc (1 / (nd.E : ℝ)) := by
  intro c x hx hR hS hPl
  obtain ⟨hn3, hb'⟩ := band_true hb
  have hn3' : 3 ≤ nd.n := Nat.le_of_ble_eq_true hn3
  refine gramOG_sound (Q := ∃ a, NearCandN (nv t + (N - nv t)) nd.n Xc (1 / (nd.E : ℝ)) x a)
    (plain := plainQ (boxB nd) (boxW nd.n) N t) ?_ hb' hR hS
  intro L mo fs hO hF hnv hwf clo chi St m X hc1 h35 h1 h2 hchi hle hI hp
  have hp' : (Bool.rec (motive := fun _ => Bool)
      (vfold true L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (vfin (placeG (boxB nd) (boxW nd.n) N t chi) L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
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
    have hI'' : ∀ p q, p < nv t → q < nv t → Enc (slot S' p q) (dot3 (x p) (x q)) := by
      intro p q hp hq
      have := hI' p q hp hq
      rwa [gg_gmat hx hp] at this
    obtain ⟨s, σ, hs, hσ1, hσ2, a, hQ⟩ := placeG_sound
      (Q0 := fun x'' => ∃ a, NearCandN (nv t + (N - nv t)) nd.n Xc (1 / (nd.E : ℝ)) x'' a) hx hI' hc0 h2
      (fun Φ CS CT u0 B hΦ hξ hk12 hbx x' lam u v hC hL =>
        ⟨_, boxB_sound hXc hΦ hξ hk12 hx hI'' hbx hC hL⟩) hfin (x' := x) ⟨fun i _ => rfl, hPl⟩
    refine nearCandN_reindex hn3' (ρ := fun i => if i < nv t then i else nv t + σ (i - nv t))
      (ε := fun i => if i < nv t then 1 else s (i - nv t)) (fun i => ?_) (fun i hi => ?_)
      (fun i j hi hj hij => ?_) (fun i hi => ?_) hQ
    · by_cases h : i < nv t
      · simp only [ite_eq_left h]
        exact Or.inl trivial
      · simp only [ite_eq_right h]
        exact hs _
    · by_cases h : i < nv t
      · simp only [ite_eq_left h]
        exact hi
      · simp only [ite_eq_right h]
        have := hσ1 (i - nv t) (by omega)
        omega
    · by_cases h : i < nv t
      · by_cases h' : j < nv t
        · simp only [ite_eq_left h, ite_eq_left h'] at hij
          exact hij
        · simp only [ite_eq_left h, ite_eq_right h'] at hij
          omega
      · by_cases h' : j < nv t
        · simp only [ite_eq_right h, ite_eq_left h'] at hij
          omega
        · simp only [ite_eq_right h, ite_eq_right h'] at hij
          have := hσ2 (i - nv t) (j - nv t) (by omega) (by omega) (by omega)
          omega
    · by_cases h : i < nv t
      · simp only [ite_eq_left h]
        funext j
        ring
      · simp only [ite_eq_right h]

/-- The maps with the indices `is` of a table have no further lines up to the number `N`. -/
theorem gramQXChunk_sound {N : Nat} {P : GPar} {tab is hs : List Nat} (h : gramQXChunk N P tab is hs = true) :
    ∀ i ∈ is, GramNoPlace P N (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramQXB N P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramQXB_sound hh

/-- The maps with the indices `is` of a table, with further lines up to the number `N`: every configuration
lies near the candidate. -/
theorem gramQChunk_sound {nd : NearData} {N : Nat} {P : GPar} {tab is hs : List Nat} {Xc : Nat → Nat → ℝ}
    (hXc : NearEnc nd Xc) (h : gramQChunk nd N P tab is hs = true) :
    ∀ i ∈ is, GramPlace P N (LinePackings.Census.PackedDisk.entry tab i) nd.n Xc (1 / (nd.E : ℝ)) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramQB nd N P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramQB_sound hXc hh

end LinePackings.Certificates.Map
