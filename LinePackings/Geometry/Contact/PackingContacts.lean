module

public import LinePackings.Geometry.CompactConfigurations
public import LinePackings.Geometry.Contact.ContactSelection
public import LinePackings.Geometry.Frames.Welch

/-! Unordered contact pairs and their compact selection. -/

@[expose] public section

namespace LinePackings

/-- Exactly one index for each unordered pair of distinct representatives. -/
abbrev PackingPair (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

noncomputable def pairValues {d N : ℕ} (X : Configuration d N) (p : PackingPair N) :
    NNReal := ‖inner ℝ (X p.val.1) (X p.val.2)‖₊

noncomputable def contactsAt {d N : ℕ} (X : Configuration d N) (c : ℝ) :
    Finset (PackingPair N) :=
  Finset.univ.filter (fun p => |inner ℝ (X p.val.1) (X p.val.2)| = c)

theorem mem_contactsAt {d N : ℕ} {X : Configuration d N} {c : ℝ} {p : PackingPair N} :
    p ∈ contactsAt X c ↔ |inner ℝ (X p.val.1) (X p.val.2)| = c := by
  simp only [contactsAt, Finset.mem_filter, Finset.mem_univ, true_and]

theorem continuous_pairValues {d N : ℕ} (p : PackingPair N) :
    Continuous (fun X : Configuration d N => pairValues X p) :=
  ((continuous_apply p.val.1).inner (continuous_apply p.val.2)).nnNorm

theorem pairValues_le_coherence {d N : ℕ} (X : Configuration d N) (p : PackingPair N) :
    (pairValues X p : ℝ) ≤ coherence X := by
  simpa only [pairValues, coe_nnNorm, Real.norm_eq_abs] using
    abs_inner_le_coherence X (ne_of_lt p.property)

theorem coherence_eq_sup_pairValues {d N : ℕ} (X : Configuration d N) :
    coherence X = ((Finset.univ.sup (pairValues X) : NNReal) : ℝ) := by
  classical
  apply le_antisymm
  · apply (coherence_le_iff X (NNReal.coe_nonneg _)).mpr
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h := NNReal.coe_le_coe.mpr (Finset.le_sup
        (f := pairValues X) (Finset.mem_univ (⟨(i, j), hlt⟩ : PackingPair N)))
      simpa only [pairValues, coe_nnNorm, Real.norm_eq_abs] using h
    · have h := NNReal.coe_le_coe.mpr (Finset.le_sup
        (f := pairValues X) (Finset.mem_univ (⟨(j, i), hgt⟩ : PackingPair N)))
      simpa only [pairValues, coe_nnNorm, Real.norm_eq_abs, real_inner_comm (X j) (X i)] using h
  · have h : Finset.univ.sup (pairValues X) ≤ NNReal.mk (coherence X) (coherence_nonneg X) :=
      Finset.sup_le (fun p _ => NNReal.coe_le_coe.mp (pairValues_le_coherence X p))
    exact NNReal.coe_le_coe.mpr h

theorem contactsAt_self_nonempty {d N : ℕ} {X : Configuration d N}
    (hc : 0 < coherence X) : (contactsAt X (coherence X)).Nonempty := by
  classical
  have hne : (Finset.univ : Finset (PackingPair N)).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [coherence_eq_sup_pairValues, he, Finset.sup_empty] at hc
    exact (lt_irrefl (0 : ℝ)) hc
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hne (pairValues X)
  refine ⟨p, mem_contactsAt.mpr ?_⟩
  rw [coherence_eq_sup_pairValues, hp]
  simp only [pairValues, coe_nnNorm, Real.norm_eq_abs]

theorem contactsAt_eq_empty_of_coherence_lt {d N : ℕ} {X : Configuration d N} {c : ℝ}
    (hc : coherence X < c) : contactsAt X c = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := abs_inner_le_coherence X (ne_of_lt p.property)
  rw [mem_contactsAt.mp hp] at h
  exact (not_lt_of_ge h) hc

/-- The coarse trace bound ensures positivity before any contact geometry is used. -/
theorem coherence_pos_of_dimension_lt_card {d N : ℕ} (hN : d < N)
    (X : Configuration d N) (hX : ∀ i, ‖X i‖ = 1) : 0 < coherence X := by
  by_contra! h
  have hzero := le_antisymm h (coherence_nonneg X)
  have hbound := welch_bound X hX
  rw [hzero] at hbound
  have hdN : (d : ℝ) < N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_le d |>.trans_lt hN)
  have hstrict := mul_lt_mul_of_pos_right hdN hNpos
  nlinarith

/-- Selection supplies one configuration with no competitive endpoint that
loses contacts and adds none. It does not yet assert geometric strict stars. -/
theorem exists_contact_minimal_configuration {d N : ℕ} {s : Set (Configuration d N)}
    (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ X ∈ s, ∀ Y ∈ s, 0 < coherence X → coherence Y ≤ coherence X →
      ¬ (contactsAt Y (coherence X) ⊂ contactsAt X (coherence X)) := by
  classical
  obtain ⟨X, hX, hmin⟩ := exists_no_contact_loss hs hne pairValues continuous_pairValues
  refine ⟨X, hX, fun Y hY hc hYX hproper => ?_⟩
  let c : NNReal := ⟨coherence X, coherence_nonneg X⟩
  have heq (Z : Configuration d N) :
      Finset.univ.filter (fun p => pairValues Z p = c) = contactsAt Z (coherence X) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, mem_contactsAt]
    simp only [Finset.mem_univ, true_and]
    rw [← NNReal.coe_inj]
    rfl
  apply hmin Y hY c (NNReal.coe_lt_coe.mp hc)
    (fun p => NNReal.coe_le_coe.mp (pairValues_le_coherence X p))
    (fun p => NNReal.coe_le_coe.mp ((pairValues_le_coherence Y p).trans hYX))
  rwa [heq Y, heq X]

end LinePackings
