module

public import LinePackings.Certificates.Geometry.SphericalStressRestriction
public import LinePackings.Certificates.Geometry.StressDarts

/-! # Signs of the restricted stress in the packed contact map -/

@[expose] public section
namespace LinePackings.Certificates.StressRestriction
open PatternStress
open scoped Classical
variable {n m : ℕ} (X : Configuration 3 n) (w : (contactsAt X (coherence X)) → ℝ)

def PositiveEdge (i j : Fin n) : Prop :=
  ∃ a : contactsAt X (coherence X), 0 < w a ∧ Between a.val i j

theorem positiveEdge_iff_dart (hn : n ≤ 12) (i j : Fin n) :
    PositiveEdge X w i j ↔ stressDarts X w (contactDartCode X i j) := by
  constructor
  · rintro ⟨a, hw, h⟩
    rcases h with h | h
    · let p : IncidentContact X i := ⟨a, Or.inl (congrArg Prod.fst h)⟩
      have hp : p.other = j := by simp [IncidentContact.other, p, h]
      exact ⟨i, p, by rw [hp], hw⟩
    · have hji : j < i := by simpa only [h] using a.val.property
      let p : IncidentContact X i := ⟨a, Or.inr (congrArg Prod.snd h)⟩
      have hp : p.other = j := by simp [IncidentContact.other, p, h, hji.ne]
      exact ⟨i, p, by rw [hp], hw⟩
  · rintro ⟨k, p, he, hw⟩
    obtain ⟨rfl, rfl⟩ := contactDartCode_injective hn X he
    exact ⟨p.val, hw, p.endpoints⟩

theorem isSupport_of_darts (hn : n ≤ 12) (f : Fin m ↪ Fin n)
    (h : ∀ i, i ∈ Set.range f ↔ ∃ d, stressDarts X w d ∧ d/24 = i.val) : IsSupport X w f :=
  fun i => (h i).trans ((exists_stressDart_at_iff hn X w i).trans (positiveVertex_iff X w i).symm)

theorem entry_of_between {i j : Fin n} (a : contactsAt X (coherence X)) (h : Between a.val i j) :
    |inner ℝ (X i) (X j)| = coherence X ∧
      contactStressMatrix X w i j = -w a * inner ℝ (X i) (X j) := by
  have hc := mem_contactsAt.mp a.property
  have hm := contactStressMatrix_apply_contact X w a
  rcases h with h | h
  · exact ⟨by simpa only [h] using hc, by simpa only [h] using hm⟩
  · rw [h] at hc hm
    rw [real_inner_comm (X j) (X i)]
    exact ⟨hc, ((contactStressMatrix_isSymm X w).apply j i).trans hm⟩

theorem entry_zero (hw : ∀ p, 0 ≤ w p) {i j : Fin n} (hij : i ≠ j)
    (h : ¬ PositiveEdge X w i j) : contactStressMatrix X w i j = 0 := by
  have ordered {a b : Fin n} (hab : a < b) (hn : ¬ PositiveEdge X w a b) :
      contactStressMatrix X w a b = 0 := by
    simp only [contactStressMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      contactPairStress_apply_of_lt X _ hab]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p.val.val = (a,b)
    · have hz := le_antisymm (not_lt.mp (fun hpos => hn ⟨p, hpos, Or.inl hp⟩)) (hw p)
      rw [hz, zero_mul]
    · rw [ite_eq_right hp, mul_zero]
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact ordered hij h
  · exact ((contactStressMatrix_isSymm X w).apply j i).trans (ordered hji (by
      rintro ⟨a, ha, he⟩
      exact h ⟨a, ha, he.symm⟩))

noncomputable def pattern (i j : Fin n) : Option Bool := by
  classical
  exact if PositiveEdge X w i j then some (decide (inner ℝ (X i) (X j) < 0)) else none

theorem pattern_eq_darts (hn : n ≤ 12) (i j : Fin n) :
    pattern X w i j = if stressDarts X w (contactDartCode X i j) then
      some (decide (inner ℝ (X i) (X j) < 0)) else none := by
  classical
  unfold pattern
  simp only [positiveEdge_iff_dart X w hn]

theorem dart_bit_iff (hn : n ≤ 12) (i j : Fin n) (b : Bool) :
    stressDarts X w (24*i.val + 2*j.val + b.toNat) ↔
      PositiveEdge X w i j ∧ decide (inner ℝ (X i) (X j) < 0) = b := by
  constructor
  · rintro ⟨v, p, he, hp⟩
    let s := decide (inner ℝ (X v) (X p.other) < 0)
    change 24*i.val + 2*j.val + b.toNat = 24*v.val + 2*p.other.val + s.toNat at he
    have bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have hb := bound b
    have hs := bound s
    have hj := j.isLt.trans_le hn
    have ho := p.other.isLt.trans_le hn
    have hi : i = v := Fin.ext (by omega)
    have he' : j = p.other := Fin.ext (by omega)
    subst i
    subst j
    have hbit : s.toNat = b.toNat := by omega
    have inj (u v : Bool) : u.toNat = v.toNat → u = v := by cases u <;> cases v <;> decide
    exact ⟨⟨p.val,hp,p.endpoints⟩,inj _ _ hbit⟩
  · rintro ⟨hp,h⟩
    simpa only [contactDartCode, h] using (positiveEdge_iff_dart X w hn i j).mp hp

/-- The two bits available to the checker determine the physical sign
table, including a geometrical contact with zero stress weight. -/
theorem pattern_eq_dart_bits (hn : n ≤ 12) (i j : Fin n) :
    pattern X w i j = if stressDarts X w (24*i.val + 2*j.val) then some false
      else if stressDarts X w (24*i.val + 2*j.val + 1) then some true else none := by
  have h₀ := dart_bit_iff X w hn i j false
  have h₁ := dart_bit_iff X w hn i j true
  simp only [Bool.toNat_false, Nat.add_zero] at h₀
  simp only [Bool.toNat_true] at h₁
  simp only [pattern, h₀, h₁]
  by_cases hp : PositiveEdge X w i j <;>
    cases decide (inner ℝ (X i) (X j) < 0) <;> simp [hp]

theorem hasStressSigns (hw : ∀ p, 0 ≤ w p) (hc : 0 < coherence X) (f : Fin m ↪ Fin n) :
    ∀ i j, i ≠ j → match pattern X w (f i) (f j) with
      | none => (contactStressMatrix X w).submatrix f f i j = 0
      | some b => signValue b * (contactStressMatrix X w).submatrix f f i j < 0 := by
  classical
  intro i j hij
  by_cases h : PositiveEdge X w (f i) (f j)
  · obtain ⟨a, ha, he⟩ := h
    have ⟨hcap, hm⟩ := entry_of_between X w a he
    have hne : inner ℝ (X (f i)) (X (f j)) ≠ 0 := fun hz => by
      rw [hz, abs_zero] at hcap
      exact hc.ne hcap
    have hedge : PositiveEdge X w (f i) (f j) := ⟨a, ha, he⟩
    by_cases hneg : inner ℝ (X (f i)) (X (f j)) < 0
    · simpa [pattern, hedge, hneg, signValue, hm] using mul_neg_of_pos_of_neg ha hneg
    · have hpos : 0 < inner ℝ (X (f i)) (X (f j)) := lt_of_le_of_ne (not_lt.mp hneg) hne.symm
      simpa [pattern, hedge, hneg, signValue, hm] using neg_lt_zero.mpr (mul_pos ha hpos)
  · simpa only [pattern, ite_eq_right h, Matrix.submatrix_apply] using entry_zero X w hw (f.injective.ne hij) h

end LinePackings.Certificates.StressRestriction
