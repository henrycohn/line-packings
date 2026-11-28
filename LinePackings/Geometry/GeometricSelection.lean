module

public import LinePackings.Geometry.Contact.ContactPerturbation
public import Mathlib.Topology.Order.LocalExtr

/-!
# Selection outside a relatively open compact family

The selected configuration is a local coherence minimum, has strictly spanning
contact stars, and forbids every competitive endpoint that loses contacts and
adds none. Compactness and relative openness of the proposed family are explicit
premises of this general selection theorem; they remain separate obligations
in each classification.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

/-- The common geometric selector, stated using the algebraic half-space test
for contact directions. In dimension three that test says that a nonempty
contact star is not contained in a closed semicircle. -/
theorem exists_strict_contact_configuration {d N : ℕ} (hN : d < N)
    {cap : ℝ} (hcap : cap < 1) (C : Set (Configuration d N)) (hC : IsCompact C)
    (hopen : IsOpen ((Subtype.val :
      {X : Configuration d N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} → Configuration d N) ⁻¹' C))
    (hne : ({X : Configuration d N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} \ C).Nonempty) :
    ∃ X : Configuration d N, IsLinePacking X ∧ coherence X ≤ cap ∧ X ∉ C ∧
      IsLocalMinOn coherence {Y : Configuration d N | ∀ i, ‖Y i‖ = 1} X ∧
      (∀ i, (∃ j, j ≠ i ∧ |inner ℝ (X i) (X j)| = coherence X) →
        ∀ u : Space d, ‖u‖ = 1 → inner ℝ (X i) u = 0 →
          ∃ j, j ≠ i ∧ |inner ℝ (X i) (X j)| = coherence X ∧
            0 < inner ℝ (X i) (X j) * inner ℝ u (X j)) ∧
      (∀ Y : Configuration d N, (∀ i, ‖Y i‖ = 1) → Y ∉ C →
        coherence Y ≤ coherence X →
          ¬ (contactsAt Y (coherence X) ⊂ contactsAt X (coherence X))) := by
  classical
  let F := {X : Configuration d N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap}
  have hcompact : IsCompact (F \ C) :=
    isCompact_diff_of_relativelyOpen (isCompact_competitiveConfigurations cap) hopen
  obtain ⟨X, hX, hmin⟩ := exists_contact_minimal_configuration hcompact hne
  have hunit : ∀ i, ‖X i‖ = 1 := hX.1.1
  have hbound : coherence X ≤ cap := hX.1.2
  have hpos : 0 < coherence X := coherence_pos_of_dimension_lt_card hN X hunit
  have houtside : ∀ᶠ Y in 𝓝 X, Y ∉ C := hC.isClosed.isOpen_compl.mem_nhds hX.2
  have hvalue : ∀ Y ∈ F \ C, coherence X ≤ coherence Y := by
    intro Y hY
    by_contra! hlt
    apply hmin Y hY hpos hlt.le
    rw [contactsAt_eq_empty_of_coherence_lt hlt]
    exact (contactsAt_self_nonempty hpos).empty_ssubset
  refine ⟨X, isLinePacking_of_coherence_lt_one X hunit (hbound.trans_lt hcap),
    hbound, hX.2, ?_, ?_, ?_⟩
  · change ∀ᶠ Y in 𝓝[{Y : Configuration d N | ∀ i, ‖Y i‖ = 1}] X, coherence X ≤ coherence Y
    filter_upwards [houtside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with Y hYC hYunit
    by_cases hYcap : coherence Y ≤ cap
    · exact hvalue Y ⟨⟨hYunit, hYcap⟩, hYC⟩
    · exact hbound.trans (le_of_not_ge hYcap)
  · intro i hcontact u hu hperp
    by_contra! hderiv
    let g : ℝ → Configuration d N := fun t => Function.update X i (tangentMotion (X i) u t)
    have hg : Continuous g := continuous_const.update i (continuous_tangentMotion (X i) u)
    have hgzero : g 0 = X := by simp [g, tangentMotion_zero]
    have hout : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∉ C := by
      have hnbhd : Cᶜ ∈ 𝓝 (g 0) := by rwa [hgzero]
      exact hg.continuousAt.eventually hnbhd
    have hstrict := eventually_tangentMotion_all_strict i u hpos hderiv
    have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (g t ∉ C ∧ (0 < t → ∀ j, j ≠ i →
          |inner ℝ (tangentMotion (X i) u t) (X j)| < coherence X)) ∧ 0 < t :=
      ((hout.and hstrict).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, ⟨htC, htstrict⟩, htpos⟩ := hevent.exists
    have htall := htstrict htpos
    have htunit : ∀ j, ‖g t j‖ = 1 := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [g, Function.update_self] using norm_tangentMotion (hunit i) hu hperp t
      · simpa only [g, Function.update_of_ne hj] using hunit j
    have htbound : coherence (g t) ≤ coherence X :=
      coherence_update_le X i _ (fun j hj => (htall j hj).le)
    have htmem : g t ∈ F \ C := ⟨⟨htunit, htbound.trans hbound⟩, htC⟩
    exact hmin (g t) htmem hpos htbound (contactsAt_update_ssubset X i _ htall hcontact)
  · intro Y hYunit hYC hYbound
    exact hmin Y ⟨⟨hYunit, hYbound.trans hbound⟩, hYC⟩ hpos hYbound

end LinePackings
