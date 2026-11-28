module

public import LinePackings.Geometry.Contact.ContactComponentMaxima
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.Linarith

/-!
# Connectedness of the nonisolated lifted contact core

Two distinct components would have a maximizing pair with scalar product
strictly between minus one and one. Strict stars force both points into edge
interiors. Their stationary unit tangents agree up to sign in dimension three;
moving both points along a common tangent contradicts maximality.

The conclusion is Mathlib connectedness on the actual graph support. Its
nonemptiness is proved from positive coherence, rather than assumed.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem lifted_contact_reachable_of_strict_stars {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) {a b : LiftedVertex N}
    (ha : ∃ w, (liftedContactGraph X).Adj a w)
    (hb : ∃ w, (liftedContactGraph X).Adj b w) :
    (liftedContactGraph X).Reachable a b := by
  by_contra hnot
  obtain ⟨x, hx, y, hy, hlo, hhi, hmax⟩ :=
    exists_maximizing_component_pair hunit hc1 ha hb hnot
  have hxnorm := norm_eq_one_of_mem_liftedComponentTrace hx
  have hynorm := norm_eq_one_of_mem_liftedComponentTrace hy
  obtain ⟨u, hu, hxu, hyu, hmotionX⟩ :=
    exists_stationary_component_tangent hunit hc0 hc1 hstar hx hynorm hlo hhi
      (by intro z hz; exact hmax z hz y hy)
  have hyx : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  obtain ⟨v, hv, hyv, hxv, hmotionY⟩ :=
    exists_stationary_component_tangent hunit hc0 hc1 hstar hy hxnorm
      (by rwa [hyx]) (by rwa [hyx]) (by
        intro z hz
        calc
          inner ℝ z x = inner ℝ x z := real_inner_comm _ _
          _ ≤ inner ℝ x y := hmax x hx z hz
          _ = inner ℝ y x := hyx.symm)
  have hmotionY' : ∀ᶠ t in 𝓝 (0 : ℝ), tangentMotion y u t ∈ liftedComponentTrace X b := by
    rcases common_unit_tangents_eq_or_neg hxnorm hynorm hu hv hlo hhi hxu hxv hyu hyv
      with h | h
    · simpa only [h] using hmotionY
    · rw [h]
      exact eventually_tangentMotion_neg_mem hmotionY
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (tangentMotion x u t ∈ liftedComponentTrace X a ∧
        tangentMotion y u t ∈ liftedComponentTrace X b) ∧ 0 < t :=
    ((hmotionX.and hmotionY').filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ⟨htx, hty⟩, ht⟩ := hevent.exists
  have hincrease := inner_lt_inner_tangentMotion_same_direction hu hxu hyu hhi ht.ne'
  exact (not_le_of_gt hincrease) (hmax _ htx _ hty)

theorem exists_lifted_contact_edge {d N : ℕ} {X : Configuration d N}
    (hc : 0 < coherence X) : ∃ u v, (liftedContactGraph X).Adj u v := by
  obtain ⟨p, hp⟩ := contactsAt_self_nonempty hc
  have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  have habs := mem_contactsAt.mp hp
  rcases (abs_eq hc.le).mp habs with h | h
  · refine ⟨(p.val.1, false), (p.val.2, false), ?_, h⟩
    exact fun heq => hne (congrArg Prod.fst heq)
  · refine ⟨(p.val.1, false), (p.val.2, true), ?_, ?_⟩
    · exact fun heq => hne (congrArg Prod.fst heq)
    · change inner ℝ (X p.val.1) (-X p.val.2) = coherence X
      rw [inner_neg_right, h, neg_neg]

/-- Delete exactly the isolated lifted vertices. The remaining actual contact
graph is nonempty and connected. -/
theorem lifted_contact_core_connected {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) :
    ((liftedContactGraph X).induce (liftedContactGraph X).support).Connected := by
  obtain ⟨a, b, hab⟩ := exists_lifted_contact_edge hc0
  let : Nonempty (liftedContactGraph X).support := ⟨⟨a, hab.mem_support_left⟩⟩
  refine ⟨?_⟩
  intro u v
  by_cases huv : u = v
  · subst v
    exact .refl _
  have hne : u.val ≠ v.val := fun h => huv (Subtype.ext h)
  obtain ⟨p⟩ := lifted_contact_reachable_of_strict_stars (a := u.val) (b := v.val)
    hunit hc0 hc1 hstar ((SimpleGraph.mem_support _).mp u.property)
      ((SimpleGraph.mem_support _).mp v.property)
  refine ⟨p.induce (liftedContactGraph X).support ?_⟩
  intro w hw
  exact SimpleGraph.mem_support_of_mem_walk_support p (SimpleGraph.Walk.not_nil_of_ne hne) hw

end LinePackings
