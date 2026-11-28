module

public import LinePackings.Certificates.Map.GramNearSound

/-! # Composing independently checked fragments of a near-candidate tree -/

@[expose] public section
namespace LinePackings.Certificates.Map

/-- Each interval starts at or below the furthest previous endpoint. The
last interval reaches the upper bound of the range being split. -/
def intervalChain (lo hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a,b) :: rest => decide (a ≤ lo) &&
      if rest.isEmpty then decide (hi ≤ b) else intervalChain b hi rest

theorem exists_interval_of_chain {lo hi : ℕ} {z : ℝ} {windows : List (ℕ × ℕ)}
    (chain : intervalChain lo hi windows = true) (hl : (lo : ℝ) ≤ z) (hu : z ≤ hi) :
    ∃ w ∈ windows, (w.1 : ℝ) ≤ z ∧ z ≤ (w.2 : ℝ) := by
  induction windows generalizing lo with
  | nil => contradiction
  | cons w windows ih =>
      obtain ⟨start, tail⟩ := Bool.and_eq_true_iff.mp chain
      have low : (w.1 : ℝ) ≤ z := (Nat.cast_le.mpr (of_decide_eq_true start)).trans hl
      by_cases hit : z ≤ (w.2 : ℝ)
      · exact ⟨w, List.mem_cons_self, low, hit⟩
      · cases windows with
        | nil =>
            have bound : hi ≤ w.2 := of_decide_eq_true tail
            exact (hit (hu.trans (Nat.cast_le.mpr bound))).elim
        | cons a as =>
            obtain ⟨r, hr, hlr, hur⟩ := ih tail (le_of_lt (lt_of_not_ge hit))
            exact ⟨r, List.mem_cons_of_mem _ hr, hlr, hur⟩

/-- Choose the certified interval containing the actual Gram entry, then
transport the state invariant through that one slot update. -/
theorem of_pair_partition {t St p q : ℕ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (hnv : nv t ≤ 12) (hp : p < nv t) (hq : q < nv t)
    (hI : SInv t (gmat x) St) (rs : List ℕ)
    (sizes : rs.all (fun r => decide (r < 2^104)) = true)
    (check : intervalChain (rLo (slot St p q)) (rHi (slot St p q))
      (rs.map fun r => (rLo r, rHi r)) = true)
    (each : ∀ r ∈ rs, SInv t (gmat x) (upd2 St (16*p+q) r) → Q) : Q := by
  have enc := hI p q hp hq
  obtain ⟨w, hw, hl, hu⟩ := exists_interval_of_chain check enc.1 enc.2
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
  exact each r hr (sinv_upd hnv hI hp hq (of_decide_eq_true (List.all_eq_true.mp sizes r hr)) ⟨hl, hu⟩)

/-- The plain-node evaluator extends an actual Gram state or refutes it.
In the first case the candidate frame comparisons give the near assignment. -/
theorem plainN_sound_of_orientations {nd : NearData} {P : GPar} {t L mo : ℕ} {c : ℝ}
    {Xc : ℕ → ℕ → ℝ} {x : ℕ → Fin 3 → ℝ} {fs : List (List ℕ)}
    (hXc : NearEnc nd Xc) (hx : ∀ i < nv t, dot3 (x i) (x i) = 1)
    (hO : OriOk true L mo t x) (hS : GramSat P t c (gmat x))
    (hnv : nv t ≤ 12) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t)
    (hF : ∀ f ∈ fs, Face t f) :
    PlainOk t c x (∃ a, NearCand t nd.n Xc (1 / (nd.E : ℝ)) x a)
      (plainN nd t L mo (cornersAll fs)) := by
  intro clo chi St m X hc1 h35 h1 h2 hchi hle hI hp
  have hp' : (Bool.rec (motive := fun _ => Bool)
      (vfold true L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (vfin (nearB nd t) L mo t (cornersAll fs) clo chi m (Nat.shiftRight X 1) St)
      (Nat.beq (Nat.land X 1) 1)) = true := hp
  cases hk : Nat.beq (Nat.land X 1) 1 with
  | false =>
      rw [hk] at hp'
      exact (vfold_sound hx hO hS hnv hc1 h35 h1 h2 hchi hle hwf hF _ _ _ hI hp').elim
  | true =>
      rw [hk] at hp'
      obtain ⟨X', S', hInv, hNear⟩ :=
        vfin_sound hx hO hS hnv hc1 h35 h1 h2 hchi hle hwf hF _ _ _ hI hp'
      exact ⟨_, nearB_sound hx hInv hXc hNear⟩

end LinePackings.Certificates.Map
