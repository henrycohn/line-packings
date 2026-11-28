module

public import LinePackings.Geometry.Contact.PackingContacts
public import LinePackings.Optimality.TangentMotion

/-! Replacing one representative and losing its contacts. -/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem coherence_update_le {d N : ℕ} (X : Configuration d N) (i : Fin N) (v : Space d)
    (hv : ∀ j, j ≠ i → |inner ℝ v (X j)| ≤ coherence X) :
    coherence (Function.update X i v) ≤ coherence X := by
  apply (coherence_le_iff _ (coherence_nonneg X)).mpr
  intro a b hab
  by_cases ha : a = i
  · subst a
    simpa only [Function.update_self, Function.update_of_ne (Ne.symm hab)] using hv b (Ne.symm hab)
  · by_cases hb : b = i
    · subst b
      simpa only [Function.update_self, Function.update_of_ne ha, real_inner_comm (X a) v]
        using hv a ha
    · simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using
        abs_inner_le_coherence X hab

theorem contactsAt_update_subset {d N : ℕ} (X : Configuration d N) (i : Fin N) (v : Space d)
    (hv : ∀ j, j ≠ i → |inner ℝ v (X j)| < coherence X) :
    contactsAt (Function.update X i v) (coherence X) ⊆ contactsAt X (coherence X) := by
  intro p hp
  have hpair := mem_contactsAt.mp hp
  have hne := ne_of_lt p.property
  by_cases ha : p.val.1 = i
  · have hb : p.val.2 ≠ i := by intro h; exact hne (ha.trans h.symm)
    simp only [ha, Function.update_self, Function.update_of_ne hb] at hpair
    exact False.elim ((ne_of_lt (hv p.val.2 hb)) hpair)
  · by_cases hb : p.val.2 = i
    · simp only [hb, Function.update_self, Function.update_of_ne ha] at hpair
      rw [real_inner_comm] at hpair
      exact False.elim ((ne_of_lt (hv p.val.1 ha)) hpair)
    · apply mem_contactsAt.mpr
      simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hpair

theorem contactsAt_update_ssubset {d N : ℕ} (X : Configuration d N) (i : Fin N) (v : Space d)
    (hv : ∀ j, j ≠ i → |inner ℝ v (X j)| < coherence X)
    (hcontact : ∃ j, j ≠ i ∧ |inner ℝ (X i) (X j)| = coherence X) :
    contactsAt (Function.update X i v) (coherence X) ⊂ contactsAt X (coherence X) := by
  classical
  apply (Finset.ssubset_iff_of_subset (contactsAt_update_subset X i v hv)).mpr
  obtain ⟨j, hji, hij⟩ := hcontact
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · let p : PackingPair N := ⟨(j, i), hlt⟩
    refine ⟨p, mem_contactsAt.mpr ?_, ?_⟩
    · simpa only [p, real_inner_comm (X j) (X i)] using hij
    · intro hp
      have he := mem_contactsAt.mp hp
      simp only [p, Function.update_self, Function.update_of_ne hji] at he
      rw [real_inner_comm] at he
      exact (ne_of_lt (hv j hji)) he
  · let p : PackingPair N := ⟨(i, j), hgt⟩
    refine ⟨p, mem_contactsAt.mpr hij, ?_⟩
    intro hp
    have he := mem_contactsAt.mp hp
    simp only [p, Function.update_self, Function.update_of_ne hji] at he
    exact (ne_of_lt (hv j hji)) he

/-- Finite continuity preserves every noncontact slack, while the explicit
motion strictly reduces every contact at the chosen vertex. -/
theorem eventually_tangentMotion_all_strict {d N : ℕ} {X : Configuration d N}
    (i : Fin N) (u : Space d) (hc : 0 < coherence X)
    (hderiv : ∀ j, j ≠ i → |inner ℝ (X i) (X j)| = coherence X →
      inner ℝ (X i) (X j) * inner ℝ u (X j) ≤ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      ∀ j, j ≠ i → |inner ℝ (tangentMotion (X i) u t) (X j)| < coherence X := by
  have hj (j : Fin N) : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < t → j ≠ i → |inner ℝ (tangentMotion (X i) u t) (X j)| < coherence X := by
    by_cases hji : j = i
    · exact Eventually.of_forall (fun _ _ hne => False.elim (hne hji))
    · have hle := abs_inner_le_coherence X (Ne.symm hji)
      rcases hle.eq_or_lt with heq | hlt
      · exact (eventually_abs_inner_tangentMotion_lt hc heq (hderiv j hji heq)).mono
          (fun _ h ht _ => h ht)
      · have hcont : Continuous (fun t => |inner ℝ (tangentMotion (X i) u t) (X j)|) :=
          ((continuous_tangentMotion (X i) u).inner continuous_const).abs
        have hevent := hcont.continuousAt.eventually_lt continuousAt_const
          (show |inner ℝ (tangentMotion (X i) u 0) (X j)| < coherence X by
            simpa only [tangentMotion_zero] using hlt)
        exact hevent.mono (fun _ h _ _ => h)
  exact (Filter.eventually_all.mpr hj).mono (fun _ h ht j hji => h j ht hji)

end LinePackings
