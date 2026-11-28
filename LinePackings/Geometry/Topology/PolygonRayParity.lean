module

public import LinePackings.Geometry.HorizontalRayCrossings
public import LinePackings.Geometry.Topology.CyclicOrderTools
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.Filter.Finite

/-! # Ray parity is locally constant off a marked polygon

The half-open convention includes vertex-height lines. At such a line,
the two actual incident edges cancel the changing endpoint contribution.
Only distinct vertex heights and avoidance of the full edge union are used;
neither an inside component nor a disk certificate is assumed.
-/

public section

namespace LinePackings

open Filter Topology

/-- The number modulo two of half-open horizontal-ray edge crossings. -/
@[expose] noncomputable def polygonRayParity {n : ℕ} (v : Fin n → ℂ) (z : ℂ) : ZMod 2 :=
  ∑ i, edgeRayParity (v i) (v (finRotate n i)) z

theorem continuous_rayAbscissa (a b : ℂ) :
    Continuous (fun z : ℂ => rayAbscissa a b z.im) :=
  continuous_const.add ((Complex.continuous_im.sub continuous_const).mul continuous_const)

theorem rayAbove_eventually_eq (a z : ℂ) (h : z.im ≠ a.im) :
    ∀ᶠ w in 𝓝 z, rayAbove a w = rayAbove a z := by
  rcases lt_or_gt_of_ne h with hl | hr
  · filter_upwards [Complex.continuous_im.continuousAt.eventually_lt
      continuousAt_const hl] with w hw
    rw [rayAbove,rayAbove,ite_eq_left hw,ite_eq_left hl]
  · filter_upwards [continuousAt_const.eventually_lt
      Complex.continuous_im.continuousAt hr] with w hw
    rw [rayAbove,rayAbove,ite_eq_right (not_lt.mpr hw.le),ite_eq_right (not_lt.mpr hr.le)]

theorem rayRight_eventually_eq (a b z : ℂ) (h : z.re ≠ rayAbscissa a b z.im) :
    ∀ᶠ w in 𝓝 z, rayRight a b w = rayRight a b z := by
  rcases lt_or_gt_of_ne h with hl | hr
  · filter_upwards [Complex.continuous_re.continuousAt.eventually_lt
      (continuous_rayAbscissa a b).continuousAt hl] with w hw
    rw [rayRight,rayRight,ite_eq_left hw,ite_eq_left hl]
  · filter_upwards [(continuous_rayAbscissa a b).continuousAt.eventually_lt
      Complex.continuous_re.continuousAt hr] with w hw
    rw [rayRight,rayRight,ite_eq_right (not_lt.mpr hw.le),ite_eq_right (not_lt.mpr hr.le)]

theorem edgeRayParity_eventually_eq {a b z : ℂ}
    (ha : z.im ≠ a.im) (hb : z.im ≠ b.im) (hz : z ∉ segment ℝ a b) :
    ∀ᶠ w in 𝓝 z, edgeRayParity a b w = edgeRayParity a b z := by
  have hends := (rayAbove_eventually_eq a z ha).and (rayAbove_eventually_eq b z hb)
  by_cases hc : rayAbove a z+rayAbove b z = 0
  · filter_upwards [hends] with w hw
    rw [edgeRayParity,edgeRayParity,hw.1,hw.2,hc,zero_mul,zero_mul]
  · have hh : (a.im ≤ z.im ∧ z.im < b.im) ∨ (b.im ≤ z.im ∧ z.im < a.im) := by
      by_contra hnot
      exact hc ((rayAbove_add a b z).trans (ite_eq_right hnot))
    have hab : a.im ≠ b.im := by
      intro heq
      exact hc (by rw [rayAbove,rayAbove,heq,zmod_two_add_self])
    have hright : z.re ≠ rayAbscissa a b z.im := by
      intro hx
      apply hz
      apply mem_segment_of_rayAbscissa_eq hab _ hx.symm
      rcases hh with hh | hh
      · exact ⟨(min_le_left _ _).trans hh.1,hh.2.le.trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans hh.1,hh.2.le.trans (le_max_left _ _)⟩
    filter_upwards [hends,rayRight_eventually_eq a b z hright] with w hw hr
    rw [edgeRayParity,edgeRayParity,hw.1,hw.2,hr]

theorem edgeRayParity_pair_of_right_eq (a o b z : ℂ)
    (h : rayRight a o z = rayRight o b z) :
    edgeRayParity a o z+edgeRayParity o b z =
      (rayAbove a z+rayAbove b z)*rayRight o b z := by
  rw [edgeRayParity,edgeRayParity,h]
  calc
    _ = (rayAbove a z+rayAbove b z)*rayRight o b z+
        (rayAbove o z+rayAbove o z)*rayRight o b z := by ring
    _ = _ := by rw [zmod_two_add_self,zero_mul,add_zero]

theorem edgeRayParity_pair_eventually_eq {a o b z : ℂ}
    (ha : a.im ≠ o.im) (hb : b.im ≠ o.im) (hy : z.im = o.im) (hz : z ≠ o) :
    ∀ᶠ w in 𝓝 z, edgeRayParity a o w+edgeRayParity o b w =
      edgeRayParity a o z+edgeRayParity o b z := by
  have hx : z.re ≠ o.re := by
    intro heq
    exact hz (Complex.ext heq hy)
  have hleft : rayAbscissa a o z.im = o.re := hy ▸ rayAbscissa_right a o ha
  have hright : rayAbscissa o b z.im = o.re := hy ▸ rayAbscissa_left o b
  have heq : rayRight a o z = rayRight o b z := by
    rw [rayRight,rayRight,hleft,hright]
  filter_upwards [rayRight_eventually_eq a o z (hleft.symm ▸ hx),
    rayRight_eventually_eq o b z (hright.symm ▸ hx),
    rayAbove_eventually_eq a z (hy.trans_ne ha.symm),
    rayAbove_eventually_eq b z (hy.trans_ne hb.symm)] with w hl hr ha' hb'
  rw [edgeRayParity_pair_of_right_eq a o b w (hl.trans (heq.trans hr.symm)),
    edgeRayParity_pair_of_right_eq a o b z heq,ha',hb',hr]

theorem polygonRayParity_eventually_eq {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℂ)
    (hgeneric : Function.Injective (fun i => (v i).im)) {z : ℂ}
    (hz : z ∉ ⋃ i, segment ℝ (v i) (v (finRotate n i))) :
    ∀ᶠ w in 𝓝 z, polygonRayParity v w = polygonRayParity v z := by
  have hnot (i : Fin n) : z ∉ segment ℝ (v i) (v (finRotate n i)) :=
    fun h => hz (Set.mem_iUnion.mpr ⟨i,h⟩)
  by_cases hheight : ∃ i, z.im = (v i).im
  · obtain ⟨i,hi⟩ := hheight
    let p := (finRotate n).symm i
    have hpi : p ≠ i := by
      intro h
      have heq := congrArg (finRotate n) h
      rw [(finRotate n).apply_symm_apply] at heq
      exact finRotate_ne_self_of_two_le (by omega) i heq.symm
    have hnext : finRotate n p = i := (finRotate n).apply_symm_apply i
    have hpair := edgeRayParity_pair_eventually_eq
      (hgeneric.ne hpi) (hgeneric.ne (finRotate_ne_self_of_two_le (by omega) i)) hi
      (fun h => hnot i (h.symm ▸ left_mem_segment ℝ (v i) (v (finRotate n i))))
    have hother (l : Fin n) (hli : l ≠ i) (hlp : l ≠ p) :
        ∀ᶠ w in 𝓝 z, edgeRayParity (v l) (v (finRotate n l)) w =
          edgeRayParity (v l) (v (finRotate n l)) z := by
      apply edgeRayParity_eventually_eq _ _ (hnot l)
      · exact fun h => hli (hgeneric (h.symm.trans hi))
      · intro h
        have heq : finRotate n l = i := hgeneric (h.symm.trans hi)
        exact hlp ((finRotate n).injective (heq.trans hnext.symm))
    let S := (Finset.univ.erase i).erase p
    have hevent : ∀ᶠ w in 𝓝 z, ∀ l ∈ S,
        edgeRayParity (v l) (v (finRotate n l)) w =
          edgeRayParity (v l) (v (finRotate n l)) z := by
      apply (Finset.eventually_all S).mpr
      intro l hl
      exact hother l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        (Finset.mem_erase.mp hl).1
    have hsplit (w : ℂ) : polygonRayParity v w =
        (∑ l ∈ S, edgeRayParity (v l) (v (finRotate n l)) w)+
          edgeRayParity (v p) (v i) w+edgeRayParity (v i) (v (finRotate n i)) w := by
      let f (l : Fin n) := edgeRayParity (v l) (v (finRotate n l)) w
      change (∑ l, f l) = (∑ l ∈ S, f l)+edgeRayParity (v p) (v i) w+f i
      calc
        _ = ((∑ l ∈ S, f l)+f p)+f i := by
          rw [Finset.sum_erase_add _ f (Finset.mem_erase.mpr ⟨hpi,Finset.mem_univ p⟩),
            Finset.sum_erase_add _ f (Finset.mem_univ i)]
        _ = _ := by rw [show f p = edgeRayParity (v p) (v i) w from congrArg
          (fun q => edgeRayParity (v p) (v q) w) hnext]
    filter_upwards [hpair,hevent] with w hp hw
    rw [hsplit w,hsplit z,add_assoc,add_assoc,hp]
    exact congrArg (fun x => x+(edgeRayParity (v p) (v i) z+
      edgeRayParity (v i) (v (finRotate n i)) z)) (Finset.sum_congr rfl hw)
  · have hlocal (i : Fin n) := edgeRayParity_eventually_eq
      (fun h => hheight ⟨i,h⟩) (fun h => hheight ⟨finRotate n i,h⟩) (hnot i)
    filter_upwards [eventually_all.mpr hlocal] with w hw
    exact Finset.sum_congr rfl (fun i _ => hw i)

end LinePackings
