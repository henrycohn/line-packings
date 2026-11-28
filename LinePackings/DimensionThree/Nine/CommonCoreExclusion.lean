module

public import LinePackings.DimensionThree.Nine.HoleCover.Coverage
import LinePackings.Geometry.CompactCongruence

/-! # The two extra lines of the common heptagonal core lie in a certified optimal frame -/

public section
namespace LinePackings.NineHoleCover
open ProjectiveCube RankThreeGram ScaledIntervals RationalBounds

private theorem patch_mem {pair : Fin 7 × Fin 7} {Y : Configuration 3 9}
    (hu : ∀ i, ‖Y i‖ = 1) (hc : coherence Y ≤ 1) (h : ∀ i, (vec pair i).Encloses (Y i)) :
    (patchGram pair).Mem Y (coherence Y) := by
  refine ⟨⟨by simpa only [patchGram,Rat.cast_zero] using coherence_nonneg Y,
    by simpa only [patchGram,Rat.cast_one] using hc⟩,?_⟩
  intro i j
  by_cases he : i=j
  · subst j
    simp [patchGram,gram,Matrix.gram_apply,hu,RationalBounds.Mem]
  · simpa only [patchGram,he,ite_false,Contains,gram,Matrix.gram_apply] using dot_mem (h i) (h j)

theorem common_core_impossible {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    (confined : NineCommonCore.Confined s.packing.val) : False := by
  obtain ⟨Q,hQ,hcore,_⟩ := confined
  have hu := hQ.unit_norm s.packing.property.1
  obtain ⟨a,i,hi⟩ := in_roots (Q 7) (hu 7)
  obtain ⟨b,j,hj⟩ := in_roots (Q 8) (hu 8)
  let signs (k : Fin 9) := if k.val = 7 then a else if k.val = 8 then b else false
  let Y : Configuration 3 9 := fun k => signValue (signs k) • Q k
  have hYc : Congruent s.packing.val Y := hQ.trans (congruent_signs _ _ (fun k => signValue_unit (signs k)))
  have hlim : coherence Y < (value table.limit : ℝ) := by
    rw [← hYc.coherence_eq]
    have h := (NineCommonCore.coherence_mem hr s).2
    exact h.trans_lt (Rat.cast_lt.mpr (by decide +kernel :
      (interval NineCommonCore.bounds).2 < value table.limit))
  have hfirst (k : Fin 7) : (table.core k).Encloses (Y (Fin.castLE (by decide) k)) := by
    have hm : Y (Fin.castLE (by decide) k) = Q (Fin.castLE (by decide) k) := by
      simp [Y,signs,Fin.castLE,show k.val ≠ 7 by omega,show k.val ≠ 8 by omega,signValue]
    rw [hm]
    exact fun c => RationalBounds.weaken (hcore k c) (core_contains k c).1 (core_contains k c).2
  have h7 : Y 7 = signValue a • Q 7 := by simp [Y,signs]
  have h8 : Y 8 = signValue b • Q 8 := by simp [Y,signs]
  have hcompat : table.Compatible (Y 7) (Y 8) := by
    refine ⟨fun k => ⟨Y (Fin.castLE (by decide) k),hfirst k,?_,?_⟩,
      (abs_inner_le_coherence Y (by decide : (7:Fin 9) ≠ 8)).trans hlim.le⟩
    · apply lt_of_le_of_lt (abs_inner_le_coherence Y _) hlim
      intro h
      have he := congrArg (fun z : Fin 9 => z.val) h
      change k.val = 7 at he
      omega
    · apply lt_of_le_of_lt (abs_inner_le_coherence Y _) hlim
      intro h
      have he := congrArg (fun z : Fin 9 => z.val) h
      change k.val = 8 at he
      omega
  obtain ⟨pair,hp,hs,ht⟩ := all_pairs i j (Y 7) (Y 8) (h7 ▸ hi) (h8 ▸ hj) hcompat
  obtain ⟨alignment,ha,he⟩ := List.mem_map.mp hp
  have hb : (patchGram pair).Mem Y (coherence Y) := by
    apply patch_mem (hYc.unit_norm s.packing.property.1)
      (hYc.coherence_eq ▸ s.packing.property.coherence_lt_one.le)
    intro k
    by_cases hk : k.val < 7
    · let j : Fin 7 := ⟨k.val,hk⟩
      have heq : Fin.castLE (by decide) j = k := Fin.ext rfl
      have hh := hfirst j
      rw [heq] at hh
      simpa [vec,hk,j] using hh
    · have hk' : k=7 ∨ k=8 := by
        by_cases h : k.val=7
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (show k.val=8 by omega))
      rcases hk' with rfl | rfl
      · exact hs
      · exact ht
  apply NineFrameCertificate.impossible s hr hYc hb alignment.2 false
  exact he ▸ List.all_eq_true.mp patches_checked alignment ha

end LinePackings.NineHoleCover
