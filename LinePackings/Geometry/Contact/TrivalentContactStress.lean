module

public import LinePackings.Geometry.Contact.PositiveContactRotation
import Mathlib.Data.Fintype.Pi

/-! # A nonzero nonnegative stress is positive at a trivalent strict star -/

public section

namespace LinePackings

private theorem fin_three_distinct_rotate : ∀ i j : Fin 3, i ≠ j →
    finRotate 3 i = j ∨ finRotate 3 j = i := by decide +kernel

private theorem fin_three_third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  decide +kernel

private theorem fin_three_univ_eq : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (Finset.univ : Finset (Fin 3)) = {i,j,k} := by decide +kernel

/-- The unit tangent equilibrium at an actual trivalent strict star has
either three zero weights or three positive weights. -/
theorem trivalent_contact_stress_zero_or_positive {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    [Fintype (OutgoingContactDart P u)] (hcard : Fintype.card (OutgoingContactDart P u) = 3)
    (weight : OutgoingContactDart P u → ℝ) (hweight : ∀ e, 0 ≤ weight e)
    (hbalance : ∑ e, weight e • contactTangent P e.val = 0) :
    (∀ e, weight e = 0) ∨ (∀ e, 0 < weight e) := by
  classical
  have hu : u ∈ (liftedContactGraph P.val).support := by
    have hne := Fintype.card_pos_iff.mp (hcard.symm ▸ (by decide : 0 < 3))
    obtain ⟨e⟩ := hne
    exact (SimpleGraph.mem_support _).mpr ⟨e.val.snd,by simpa only [e.property] using e.val.adj⟩
  obtain ⟨ρ,_,hρ,hcycle,_⟩ := exists_positive_contact_rotation P hc hstar
  obtain ⟨n,_,e,he⟩ := hcycle u hu
  have hn : n = 3 := by simpa only [Fintype.card_fin,hcard] using Fintype.card_congr e
  subst n
  let v := liftedPoint P.val u
  let T (i : Fin 3) := contactTangent P (e i).val
  let a (i : Fin 3) := weight (e i)
  have hdet (i : Fin 3) : 0 < tripleDet v (T i) (T (finRotate 3 i)) := by
    have hh := ((hρ _ _).mp (he i)).2.1
    simpa only [v,T,(e i).property] using hh
  have hne (i j : Fin 3) (hij : i ≠ j) : tripleDet v (T i) (T j) ≠ 0 := by
    rcases fin_three_distinct_rotate i j hij with h | h
    · rw [← h]
      exact (hdet i).ne'
    · have hh := hdet j
      rw [h,tripleDet_swap_right] at hh
      exact (ne_of_lt (neg_pos.mp hh))
  have hsum : ∑ i, a i • T i = 0 :=
    (Equiv.sum_comp e (fun d : OutgoingContactDart P u => weight d • contactTangent P d.val)).trans hbalance
  have hzero (i : Fin 3) (hi : a i = 0) (j : Fin 3) : a j = 0 := by
    by_cases heq : j = i
    · rwa [heq]
    obtain ⟨k,hki,hkj⟩ := fin_three_third i j (Ne.symm heq)
    have h := congrArg (tripleDetForm v (T k)) hsum
    rw [map_sum,map_zero,fin_three_univ_eq i j k (Ne.symm heq) hki.symm hkj.symm,
      Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_singleton,(Ne.symm heq),hki.symm,or_self,not_false_eq_true]),
      Finset.sum_pair hkj.symm] at h
    simp only [map_smul,tripleDetForm_apply,smul_eq_mul,hi,zero_mul,zero_add,tripleDet_self_right,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hne k j hkj)
  by_cases hz : ∀ d, weight d = 0
  · exact Or.inl hz
  · right
    intro d
    by_contra hnot
    have hd : a (e.symm d) = 0 := by
      simpa only [a,Equiv.apply_symm_apply] using le_antisymm (le_of_not_gt hnot) (hweight d)
    exact hz (fun f => by simpa only [a,Equiv.apply_symm_apply] using hzero (e.symm d) hd (e.symm f))

end LinePackings
