module

public import LinePackings.Geometry.Contact.ContactStars
public import LinePackings.Optimality.LinePackingBounds
import Mathlib.Tactic.FunProp

/-! # Restriction of a local minimizer to its nonisolated core

The omitted representatives are held fixed. Every pair meeting them has
strict slack, and finiteness keeps those slacks strict on a neighborhood.
-/

public section

namespace LinePackings

open Filter Set Topology

theorem restrict_contact_core {d n N : ℕ} (hn : n ≤ N) (P : LinePacking d N)
    (hc : 0 < coherence P.val)
    (hslack : ∀ i j : Fin N, i ≠ j → (n ≤ i.val ∨ n ≤ j.val) →
      |inner ℝ (P.val i) (P.val j)| < coherence P.val)
    (hs : StrictContactStars P.val)
    (hm : IsLocalMinOn coherence {X : Configuration d N | ∀ i, ‖X i‖ = 1} P.val) :
    let Y := P.val ∘ Fin.castLE hn
    IsLinePacking Y ∧ coherence Y = coherence P.val ∧ StrictContactStars Y ∧
      IsLocalMinOn coherence {X : Configuration d n | ∀ i, ‖X i‖ = 1} Y := by
  classical
  let f : Fin n → Fin N := Fin.castLE hn
  let Y := P.val ∘ f
  have hinj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (@Fin.val N) h)
  have hu (i : Fin n) : ‖Y i‖ = 1 := P.property.1 _
  have hle : coherence Y ≤ coherence P.val := (coherence_le_iff Y (coherence_nonneg _)).mpr
    (fun _ _ hij => abs_inner_le_coherence P.val (hinj.ne hij))
  have same : coherence Y = coherence P.val := by
    obtain ⟨p,hp⟩ := contactsAt_self_nonempty hc
    have he := mem_contactsAt.mp hp
    have hlt (h : n ≤ p.val.1.val ∨ n ≤ p.val.2.val) := (hslack _ _ p.property.ne h).ne he
    let i : Fin n := ⟨p.val.1.val, by by_contra! h; exact hlt (Or.inl h)⟩
    let j : Fin n := ⟨p.val.2.val, by by_contra! h; exact hlt (Or.inr h)⟩
    have hij : i ≠ j := fun hij => p.property.ne (Fin.ext (congrArg (@Fin.val n) hij))
    exact le_antisymm hle (he ▸ abs_inner_le_coherence Y hij)
  have hY := isLinePacking_of_coherence_lt_one Y hu (hle.trans_lt P.property.coherence_lt_one)
  refine ⟨hY,same,?_,?_⟩
  · intro i hi u hun hut
    obtain ⟨j,hj⟩ := hi
    have he := mem_contactNeighbors.mp hj
    have hj' : f j ∈ contactNeighbors P.val (f i) :=
      mem_contactNeighbors.mpr ⟨hinj.ne he.1, he.2.trans same⟩
    obtain ⟨q,hq,hpos⟩ := hs (f i) ⟨_,hj'⟩ u hun hut
    have heq := mem_contactNeighbors.mp hq
    have hqin : q.val < n := by
      by_contra! h
      exact (hslack _ _ heq.1.symm (Or.inr h)).ne heq.2
    let a : Fin n := ⟨q.val,hqin⟩
    have hfa : f a = q := rfl
    have hai : a ≠ i := fun h => heq.1 (hfa.symm.trans (congrArg f h))
    exact ⟨a,mem_contactNeighbors.mpr ⟨hai, heq.2.trans same.symm⟩,hpos⟩
  · let S (m : ℕ) := {X : Configuration d m | ∀ i, ‖X i‖ = 1}
    let extend (Q : Configuration d n) (i : Fin N) := if h : i.val < n then Q ⟨i.val,h⟩ else P.val i
    have hinit : extend Y = P.val := by funext i; dsimp only [extend]; split <;> rfl
    have hcont : Continuous extend := by
      apply continuous_pi
      intro i
      dsimp only [extend]
      split
      · exact continuous_apply _
      · exact continuous_const
    have hmaps : S n ⊆ extend ⁻¹' S N := by
      intro Q hQ i
      dsimp only [extend]
      split
      · exact hQ _
      · exact P.property.1 _
    have hmin : IsLocalMinOn (coherence ∘ extend) (S n) Y :=
      (hinit.symm ▸ hm : IsLocalMinOn coherence (S N) (extend Y)).comp_continuousOn hmaps hcont.continuousOn hu
    have hsmall : ∀ᶠ Q in 𝓝 Y, ∀ i j : Fin N, i ≠ j → (n ≤ i.val ∨ n ≤ j.val) →
        |inner ℝ (extend Q i) (extend Q j)| < coherence P.val := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases h : i ≠ j ∧ (n ≤ i.val ∨ n ≤ j.val)
      · have hbase : |inner ℝ (extend Y i) (extend Y j)| < coherence P.val := by
          rw [hinit]; exact hslack i j h.1 h.2
        have hnear : ∀ᶠ Q in 𝓝 Y, |inner ℝ (extend Q i) (extend Q j)| < coherence P.val := (isOpen_lt (f := fun Q => |inner ℝ (extend Q i) (extend Q j)|)
          (by fun_prop) continuous_const).mem_nhds hbase
        exact hnear.mono (fun _ hh _ _ => hh)
      · exact Filter.Eventually.of_forall fun _ hij hout => (h ⟨hij,hout⟩).elim
    change ∀ᶠ Q in nhdsWithin Y (S n), coherence Y ≤ coherence Q
    filter_upwards [hmin, hsmall.filter_mono nhdsWithin_le_nhds] with Q hQ hsmallQ
    change coherence (extend Y) ≤ coherence (extend Q) at hQ
    rw [hinit] at hQ
    obtain ⟨p,hp⟩ := contactsAt_self_nonempty (hc.trans_le hQ)
    have he := mem_contactsAt.mp hp
    have hin (hout : n ≤ p.val.1.val ∨ n ≤ p.val.2.val) :=
      (not_lt_of_ge hQ) (he ▸ hsmallQ _ _ p.property.ne hout)
    let i : Fin n := ⟨p.val.1.val,by by_contra! h; exact hin (Or.inl h)⟩
    let j : Fin n := ⟨p.val.2.val,by by_contra! h; exact hin (Or.inr h)⟩
    have hij : i ≠ j := fun h => p.property.ne (Fin.ext (congrArg (@Fin.val n) h))
    have h₁ : extend Q p.val.1 = Q i := dite_eq_left i.isLt
    have h₂ : extend Q p.val.2 = Q j := dite_eq_left j.isLt
    rw [h₁,h₂] at he
    exact same.le.trans (hQ.trans (he ▸ abs_inner_le_coherence Q hij))

end LinePackings
