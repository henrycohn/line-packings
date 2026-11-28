module

public import LinePackings.Certificates.Map.NearEnclosure
public import LinePackings.Certificates.Map.GramNearStatement
public import LinePackings.Certificates.Map.GramPairSound

/-!
# Trees whose leaves may end in the neighbourhood of a candidate: the soundness

`gramNB_sound`: if the test of `LinePackings.Certificates.Map.GramNearKernel` accepts a hint for a map, with data that enclose
the coordinates `Xc` of a candidate (`NearEnc`), then the statement `GramNear` holds: every configuration of the
map lies near the candidate.

* `cmpB_sound`: the comparison of a range with the enclosure of a coordinate of the candidate.
* `crd_signed`: the coordinates of the vectors `± x_i` in the frame of three of them are those of the vectors
  `x_i` in their frame, with signs; the numbers `κ` and `θ` of the two frames agree.
* `nearB_sound`: a state that satisfies the invariant and passes `nearB` gives `NearCand`, with the assignment
  that the test reads. The claims are sound by `frameB_sound` and `vertB_sound` of the long entries, and the
  coordinates of a unit vector lie in `[-1, 1]` (`frame_coords`).
* The shared fold `vfin_sound` preserves the Gram enclosure through every accepted claim.
-/

public section

namespace LinePackings.Certificates.Map

open LinePackings.Certificates.CandidateCoordinates

/-! ## Signs -/

theorem sxn_eq (a b : Bool) : sxn a b = decide (a = b) := by cases a <;> cases b <;> rfl

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by
  cases b
  · rw [sg_false]; norm_num
  · rw [sg_true]; norm_num

theorem sg_sxn (a b : Bool) : sg (sxn a b) = sg a * sg b := by
  cases a <;> cases b <;> rw [sxn_eq] <;> simp [sg_true, sg_false]

/-! ## The comparison with the candidate -/

theorem cmpB_sound {pos : Bool} {R lo hi S1 E : Nat} {v Xv : ℝ} (h : cmpB pos R lo hi S1 E = true)
    (hR : Enc R v) (hv : v ≤ 1) (hS : 1 ≤ S1) (hE : 1 ≤ E)
    (hX : (lo : ℝ) ≤ (S1 : ℝ) * (Xv + 2) ∧ (S1 : ℝ) * (Xv + 2) ≤ (hi : ℝ)) :
    |sg pos * v - Xv| ≤ 1 / (E : ℝ) := by
  have hD := DR_pos
  obtain ⟨h1, h2⟩ := band_true h
  have n1 : shi pos R * (S1 * E) ≤ DN * (lo * E + S1) := Nat.le_of_ble_eq_true h1
  have n2 : DN * (hi * E) ≤ slo pos R * (S1 * E) + DN * S1 := Nat.le_of_ble_eq_true h2
  have c1 : ((shi pos R * (S1 * E) : Nat) : ℝ) ≤ ((DN * (lo * E + S1) : Nat) : ℝ) := by exact_mod_cast n1
  have c2 : ((DN * (hi * E) : Nat) : ℝ) ≤ ((slo pos R * (S1 * E) + DN * S1 : Nat) : ℝ) := by exact_mod_cast n2
  push_cast at c1 c2
  rw [DN_cast] at c1 c2
  obtain ⟨e1, e2⟩ := signed_enc hR hv pos
  have hS' : (1 : ℝ) ≤ S1 := by exact_mod_cast hS
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hEpos : (0 : ℝ) < E := by linarith
  have hSpos : (0 : ℝ) < S1 := by linarith
  have hSE : (0 : ℝ) < (S1 : ℝ) * E := mul_pos hSpos hEpos
  have hDS : (0 : ℝ) < DR * S1 := mul_pos hD hSpos
  generalize sg pos * v = w at e1 e2 ⊢
  -- the upper bound
  have u1 := mul_le_mul_of_nonneg_right e2 hSE.le
  have u2 : DR * ((lo : ℝ) * E + S1) ≤ DR * ((S1 : ℝ) * (Xv + 2) * E + S1) := by
    have t := mul_le_mul_of_nonneg_right hX.1 hEpos.le
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le
  have u3 : DR * S1 * ((E : ℝ) * (w + 2)) ≤ DR * S1 * ((E : ℝ) * (Xv + 2) + 1) := by linarith
  have u4 : (E : ℝ) * (w + 2) ≤ (E : ℝ) * (Xv + 2) + 1 := le_of_mul_le_mul_left u3 hDS
  -- the lower bound
  have l1 := mul_le_mul_of_nonneg_right e1 hSE.le
  have l2 : DR * ((S1 : ℝ) * (Xv + 2) * E) ≤ DR * ((hi : ℝ) * E) := by
    have t := mul_le_mul_of_nonneg_right hX.2 hEpos.le
    exact mul_le_mul_of_nonneg_left t hD.le
  have l3 : DR * S1 * ((E : ℝ) * (Xv + 2)) ≤ DR * S1 * ((E : ℝ) * (w + 2) + 1) := by linarith
  have l4 : (E : ℝ) * (Xv + 2) ≤ (E : ℝ) * (w + 2) + 1 := le_of_mul_le_mul_left l3 hDS
  have a1 : w - Xv ≤ 1 / (E : ℝ) := by
    rw [le_div_iff₀ hEpos]
    linarith
  have a2 : Xv - w ≤ 1 / (E : ℝ) := by
    rw [le_div_iff₀ hEpos]
    linarith
  exact abs_le.mpr ⟨by linarith, a1⟩

/-! ## Coordinates of signed vectors -/

/-- The coordinates of the vectors `± x_i` in the frame of three of them. -/
theorem crd_signed {g : Nat → Nat → ℝ} {a0 a1 a2 ai X Y Z F A B κ η θ σ τ : ℝ} (i : Nat)
    (h0 : a0 * a0 = 1) (h1 : a1 * a1 = 1) (h2 : a2 * a2 = 1) (_hi : ai * ai = 1)
    (g01 : g 0 1 = a0 * a1 * X) (g02 : g 0 2 = a0 * a2 * Y) (g12 : g 1 2 = a1 * a2 * Z)
    (gi0 : g i 0 = ai * a0 * F) (gi1 : g i 1 = ai * a1 * A) (gi2 : g i 2 = ai * a2 * B)
    (hκ : 0 < κ) (hκ2 : κ ^ 2 = 1 - X ^ 2) (hη : η * κ = Z - X * Y) (hθ : 0 < θ)
    (hθ2 : θ ^ 2 = 1 - Y ^ 2 - η ^ 2) (hσ : σ * κ = A - X * F) (hτ : τ * θ = B - Y * F - η * σ) :
    crd g i 0 = ai * a0 * F ∧ crd g i 1 = ai * a1 * σ ∧ crd g i 2 = ai * a2 * τ := by
  have eK : frK g = κ := by
    unfold frK
    have e : 1 - (a0 * a1 * X) ^ 2 = κ ^ 2 := by
      rw [hκ2]
      linear_combination (-(a1 * a1 * X ^ 2)) * h0 - X ^ 2 * h1
    rw [g01, e]
    exact Real.sqrt_sq hκ.le
  have eE : frE g = a1 * a2 * η := by
    unfold frE
    rw [eK, g12, g01, g02, div_eq_iff hκ.ne']
    linear_combination (-(a1 * a2)) * hη - (a1 * a2 * X * Y) * h0
  have eT : frT g = θ := by
    unfold frT
    have e : 1 - (a0 * a2 * Y) ^ 2 - (a1 * a2 * η) ^ 2 = θ ^ 2 := by
      rw [hθ2]
      linear_combination (-(a2 * a2 * Y ^ 2)) * h0 - Y ^ 2 * h2 - (a2 * a2 * η ^ 2) * h1 - η ^ 2 * h2
    rw [eE, g02, e]
    exact Real.sqrt_sq hθ.le
  have c1' : (g i 1 - g 0 1 * g i 0) / frK g = ai * a1 * σ := by
    rw [eK, gi1, g01, gi0, div_eq_iff hκ.ne']
    linear_combination (-(ai * a1)) * hσ - (ai * a1 * X * F) * h0
  refine ⟨?_, ?_, ?_⟩
  · unfold crd
    rw [ite_eq_left rfl, gi0]
  · unfold crd
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, c1']
  · unfold crd
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), c1', eE, eT, gi2, g02, gi0, div_eq_iff hθ.ne']
    linear_combination (-(ai * a2)) * hτ - (ai * a2 * Y * F) * h0 - (ai * a2 * η * σ) * h1

/-! ## The assignment -/

/-- The assignment that the test reads from the data `X`. -/
noncomputable def asg (n X : Nat) : List (Nat × Bool) := (List.range n).map fun i => (nV X i, nS X i)

theorem asg_getD {n X i : Nat} (h : i < n) : (asg n X).getD i (0, true) = (nV X i, nS X i) := by
  unfold asg
  simp [List.getD_eq_getElem?_getD, h]

theorem aV_asg {n X i : Nat} (h : i < n) : aV (asg n X) i = nV X i := by
  unfold aV
  rw [asg_getD h]

theorem aS_asg {n X i : Nat} (h : i < n) : aS (asg n X) i = sg (nS X i) := by
  unfold aS sg
  rw [asg_getD h]

theorem aGram_asg {n X : Nat} {x : Nat → Fin 3 → ℝ} {i j : Nat} (hi : i < n) (hj : j < n) :
    aGram x (asg n X) i j = sg (nS X i) * sg (nS X j) * dot3 (x (nV X i)) (x (nV X j)) := by
  unfold aGram
  rw [aS_asg hi, aS_asg hj, aV_asg hi, aV_asg hj]

theorem nR_lt (n X k : Nat) : nR n X k < 2 ^ 104 := Nat.lt_of_le_of_lt Nat.and_le_right M104_lt

/-! ## The test of a state -/

section Near

variable {P : GPar} {t : Nat} {c : ℝ} {x : Nat → Fin 3 → ℝ} {nd : NearData} {Xc : Nat → Nat → ℝ}

/-- A state whose slots enclose the inner products of `m` unit vectors and that passes the test lies near the
candidate. -/
theorem nearBN_sound {m St X : Nat} (hx : ∀ i, i < m → dot3 (x i) (x i) = 1)
    (hI' : ∀ p q, p < m → q < m → Enc (slot St p q) (dot3 (x p) (x q)))
    (hXc : NearEnc nd Xc) (h : nearBN nd m St X = true) :
    NearCandN m nd.n Xc (1 / (nd.E : ℝ)) x (asg nd.n X) := by
  obtain ⟨hn3, r1⟩ := band_true h
  obtain ⟨hS1, r2⟩ := band_true r1
  obtain ⟨hE, r3⟩ := band_true r2
  obtain ⟨hdist, r4⟩ := band_true r3
  obtain ⟨hfr, hall⟩ := band_true r4
  have n3 : 3 ≤ nd.n := Nat.le_of_ble_eq_true hn3
  have hS1' : 1 ≤ nd.S1 := Nat.le_of_ble_eq_true hS1
  have hE' : 1 ≤ nd.E := Nat.le_of_ble_eq_true hE
  have hone := allLt_true hall
  have hv : ∀ i, i < nd.n → nV X i < m := by
    intro i hi
    have h1 : nV X i + 1 ≤ m := Nat.le_of_ble_eq_true (band_true (hone i hi)).1
    omega
  have hu := hv 0 (by omega)
  have hv1 := hv 1 (by omega)
  have hw := hv 2 (by omega)
  have hU := hx _ hu
  have hV := hx _ hv1
  have hW := hx _ hw
  have hgram : 0 ≤ 1 + 2 * dot3 (x (nV X 0)) (x (nV X 1)) * dot3 (x (nV X 0)) (x (nV X 2))
      * dot3 (x (nV X 1)) (x (nV X 2)) - dot3 (x (nV X 0)) (x (nV X 1)) ^ 2
      - dot3 (x (nV X 0)) (x (nV X 2)) ^ 2 - dot3 (x (nV X 1)) (x (nV X 2)) ^ 2 := by
    have := gram3_nonneg (x (nV X 0)) (x (nV X 1)) (x (nV X 2))
    rw [hU, hV, hW] at this
    linarith
  obtain ⟨κ, η, θ, hκ, hκ2, hη, hθ, hθ2, eq, eh, eH⟩ := frameB_sound hfr (slot_lt _ _ _) (slot_lt _ _ _)
    (nR_lt _ _ _) (nR_lt _ _ _) (nR_lt _ _ _) (hI' _ _ hu hv1) (hI' _ _ hu hw) (hI' _ _ hv1 hw) hgram
  obtain ⟨σ, τ, hσ, hτ, hdot⟩ := frame_coords hU hV hW hκ hκ2 hη hθ hθ2
  -- the coordinates of a unit vector lie in `[-1, 1]`
  have unit : ∀ B, dot3 B B = 1 →
      dot3 B (x (nV X 0)) ≤ 1 ∧ (-1 ≤ σ B ∧ σ B ≤ 1) ∧ (-1 ≤ τ B ∧ τ B ≤ 1) := by
    intro B hB
    have h := hdot B B
    rw [hB] at h
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith [mul_self_nonneg (dot3 B (x (nV X 0))), mul_self_nonneg (σ B), mul_self_nonneg (τ B),
        mul_self_nonneg (σ B - 1), mul_self_nonneg (σ B + 1), mul_self_nonneg (τ B - 1),
        mul_self_nonneg (τ B + 1), mul_self_nonneg (dot3 B (x (nV X 0)) - 1)]
  refine ⟨fun i hi => by rw [aV_asg hi]; exact hv i hi, ?_, ?_⟩
  · intro i j hji hi
    rw [aV_asg hi, aV_asg (by omega)]
    intro e
    have hb : bnot (Nat.beq (nV X i) (nV X j)) = true := allLt_true (allLt_true hdist i hi) j hji
    have hbe : Nat.beq (nV X i) (nV X j) = true := by
      rw [e]
      exact Nat.beq_refl _
    rw [hbe] at hb
    exact Bool.noConfusion hb
  · intro i hi k hk
    obtain ⟨_, q1⟩ := band_true (hone i hi)
    obtain ⟨hvert, q2⟩ := band_true q1
    obtain ⟨hc0, q3⟩ := band_true q2
    obtain ⟨hc1, hc2⟩ := band_true q3
    have hA := hx _ (hv i hi)
    obtain ⟨uF, uσ, uτ⟩ := unit _ hA
    obtain ⟨esi, eti⟩ := vertB_sound hvert (slot_lt _ _ _) (slot_lt _ _ _) (nR_lt _ _ _) (nR_lt _ _ _)
      (nR_lt _ _ _) (slot_lt _ _ _) (nR_lt _ _ _) (nR_lt _ _ _) (hI' _ _ hu hv1) (hI' _ _ hu hw) eq eh eH
      (hI' _ _ (hv i hi) hu) (hI' _ _ (hv i hi) hv1) (hI' _ _ (hv i hi) hw) hκ hθ (hσ _) (hτ _) uσ uτ
    obtain ⟨c0, c1, c2⟩ := crd_signed (g := aGram x (asg nd.n X)) i (sg_sq (nS X 0)) (sg_sq (nS X 1))
      (sg_sq (nS X 2)) (sg_sq (nS X i)) (aGram_asg (by omega) (by omega)) (aGram_asg (by omega) (by omega))
      (aGram_asg (by omega) (by omega)) (aGram_asg hi (by omega)) (aGram_asg hi (by omega))
      (aGram_asg hi (by omega)) hκ hκ2 hη hθ hθ2 (hσ _) (hτ _)
    have e0 := cmpB_sound hc0 (hI' _ _ (hv i hi) hu) uF hS1' hE' (hXc i hi 0 (by norm_num))
    have e1 := cmpB_sound hc1 esi uσ.2 hS1' hE' (hXc i hi 1 (by norm_num))
    have e2 := cmpB_sound hc2 eti uτ.2 hS1' hE' (hXc i hi 2 (by norm_num))
    rw [sg_sxn] at e0 e1 e2
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · rw [c0]
      exact e0
    · rw [c1]
      exact e1
    · rw [c2]
      exact e2

/-- A state that satisfies the invariant and passes the test lies near the candidate. -/
theorem nearB_sound {St X : Nat} (hx : ∀ i, i < nv t → dot3 (x i) (x i) = 1) (hI : SInv t (gmat x) St)
    (hXc : NearEnc nd Xc) (h : nearB nd t St X = true) :
    NearCand t nd.n Xc (1 / (nd.E : ℝ)) x (asg nd.n X) := by
  refine nearBN_sound hx ?_ hXc h
  intro p q hp hq
  have := hI p q hp hq
  rwa [gg_gmat hx hp] at this

end Near

/-- **Soundness of the test with leaves near a candidate.** If the test accepts a hint for the map `t` and
its data enclose the coordinates `Xc` of a candidate, then every configuration of unit vectors of `ℝ³` whose
determinants have the signs that the map prescribes and whose inner products satisfy the system of `t` lies
near the candidate, with the tolerance `1 / E`. -/
theorem gramNB_sound {nd : NearData} {P : GPar} {t h : Nat} {Xc : Nat → Nat → ℝ} (hXc : NearEnc nd Xc)
    (hb : gramNB nd P t h = true) : GramNear P t nd.n Xc (1 / (nd.E : ℝ)) := by
  intro c x hx hR hS
  refine gramOG_sound (Q := ∃ a, NearCand t nd.n Xc (1 / (nd.E : ℝ)) x a) (plain := plainN nd t) ?_ hb hR hS
  intro L mo fs hO hF hnv hwf clo chi St m X hc1 h35 h1 h2 hchi hle hI hp
  have hp' : (Bool.rec (motive := fun _ => Bool)
      (vfold true L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (vfin (nearB nd t) L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (Nat.beq (Nat.land X 1) 1)) = true := hp
  cases hk : Nat.beq (Nat.land X 1) 1 with
  | false =>
    rw [hk] at hp'
    exact (vfold_sound hx hO hS hnv hc1 h35 h1 h2 hchi hle hwf hF
      _ _ _ hI hp').elim
  | true =>
    rw [hk] at hp'
    obtain ⟨X',S',hInv,hNear⟩ := vfin_sound hx hO hS hnv hc1 h35 h1 h2 hchi hle hwf hF _ _ _ hI hp'
    exact ⟨_,nearB_sound hx hInv hXc hNear⟩

/-- The maps with the indices `is` of a table: every configuration lies near the candidate. -/
theorem gramNChunk_sound {nd : NearData} {P : GPar} {tab is hs : List Nat} {Xc : Nat → Nat → ℝ}
    (hXc : NearEnc nd Xc) (h : gramNChunk nd P tab is hs = true) :
    ∀ i ∈ is, GramNear P (LinePackings.Census.PackedDisk.entry tab i) nd.n Xc (1 / (nd.E : ℝ)) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramNB nd P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramNB_sound hXc hh

end LinePackings.Certificates.Map
