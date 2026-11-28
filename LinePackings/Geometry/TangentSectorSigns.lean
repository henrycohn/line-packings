module

public import LinePackings.Geometry.Spherical.SphereTangentDeterminant
public import LinePackings.Geometry.Topology.CyclicOrderTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # One outward sign around a disjoint tangent-sector cycle

Two short sectors sharing a ray cannot lie on the same side of that ray.
Their determinant signs therefore agree in cyclic order. This is proved
for the given whole family, without choosing a second enumeration.
-/

public section

namespace LinePackings

theorem positivePairSector_comm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) : positivePairSector a b = positivePairSector b a := by
  ext z
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨t,s,ht,hs,(add_comm _ _).trans h⟩
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨t,s,ht,hs,(add_comm _ _).trans h⟩

theorem disjoint_positivePairSectors_of_local_images
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : E → X) {a b c d : E} {ε : ℝ} (hε : 0 < ε)
    (hdis : Disjoint (m '' (Metric.ball 0 ε ∩ positivePairSector a b))
      (m '' (Metric.ball 0 ε ∩ positivePairSector c d))) :
    Disjoint (positivePairSector a b) (positivePairSector c d) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  let t := ε/(1+‖z‖)
  have hden : 0 < 1+‖z‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z)
  have ht : 0 < t := div_pos hε hden
  have hball : t • z ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    calc
      t*‖z‖ < t*(1+‖z‖) := mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) ht
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  exact Set.disjoint_left.mp hdis
    ⟨t • z,⟨hball,positivePairSector_smul_mem ht hz⟩,rfl⟩
    ⟨t • z,⟨hball,positivePairSector_smul_mem ht hz'⟩,rfl⟩

theorem tangent_sector_det_mul_pos (p : UnitSphere (Space 3))
    {a b c : sphereTangentPlane p}
    (hab : LinearIndependent ℝ ![a,b]) (hbc : LinearIndependent ℝ ![b,c])
    (hdis : Disjoint (positivePairSector a b) (positivePairSector b c)) :
    0 < tripleDet p.val a.val b.val * tripleDet p.val b.val c.val := by
  obtain ⟨s,t,hc⟩ := exists_tangent_pair_coordinates p hab c
  have hcval : c.val = s • a.val+t • b.val := congrArg Subtype.val hc
  have hd : tripleDet p.val b.val c.val = -s * tripleDet p.val a.val b.val := by
    rw [hcval,tripleDet_add_right,tripleDet_smul_right,tripleDet_smul_right,
      tripleDet_self_right,mul_zero,add_zero,tripleDet_swap_right]
    ring
  have hsle : s ≤ 0 := by
    by_contra hn
    have hs : 0 < s := lt_of_not_ge hn
    have ht : 0 < t+|t|+1 := by linarith only [neg_le_abs t]
    have hnorm : 0 < |t|+1 := add_pos_of_nonneg_of_pos (abs_nonneg t) zero_lt_one
    have hleft : (|t|+1) • b+c ∈ positivePairSector a b := by
      refine ⟨s,t+|t|+1,hs,ht,?_⟩
      rw [hc]
      module
    have hright : (|t|+1) • b+c ∈ positivePairSector b c :=
      ⟨|t|+1,1,hnorm,zero_lt_one,by rw [one_smul]⟩
    exact Set.disjoint_left.mp hdis hleft hright
  have hsne : s ≠ 0 := by
    intro hs
    apply tripleDet_ne_zero_of_tangent_linearIndependent p hbc
    rw [hd,hs,neg_zero,zero_mul]
  have hs : 0 < -s := neg_pos.mpr (lt_of_le_of_ne hsle hsne)
  have hsq : 0 < (tripleDet p.val a.val b.val)^2 :=
    sq_pos_of_ne_zero (tripleDet_ne_zero_of_tangent_linearIndependent p hab)
  rw [hd]
  calc
    tripleDet p.val a.val b.val * (-s * tripleDet p.val a.val b.val) =
        (-s)*(tripleDet p.val a.val b.val)^2 := by ring
    _ > 0 := mul_pos hs hsq

theorem tangent_sector_cycle_uniform_sign (p : UnitSphere (Space 3))
    {n : ℕ} (hn : 2 ≤ n) (v : Fin n → sphereTangentPlane p)
    (hli : ∀ i, LinearIndependent ℝ ![v i,v (finRotate n i)])
    (hdis : Pairwise fun i j => Disjoint
      (positivePairSector (v i) (v (finRotate n i)))
      (positivePairSector (v j) (v (finRotate n j)))) :
    (∀ i, 0 < tripleDet p.val (v i).val (v (finRotate n i)).val) ∨
    (∀ i, tripleDet p.val (v i).val (v (finRotate n i)).val < 0) := by
  let d : Fin n → ℝ := fun i => tripleDet p.val (v i).val (v (finRotate n i)).val
  have hd (i : Fin n) : d i ≠ 0 := tripleDet_ne_zero_of_tangent_linearIndependent p (hli i)
  have hstep (i : Fin n) : 0 < d i ↔ 0 < d (finRotate n i) := by
    have hm := tangent_sector_det_mul_pos p (hli i) (hli (finRotate n i))
      (hdis (finRotate_ne_self_of_two_le hn i).symm)
    rcases mul_pos_iff.mp hm with h | h
    · exact ⟨fun _ => h.2,fun _ => h.1⟩
    · exact ⟨fun hi => False.elim (lt_asymm hi h.1),fun hi => False.elim (lt_asymm hi h.2)⟩
  have hall (i : Fin n) : 0 < d i ↔ 0 < d ⟨0,by omega⟩ :=
    iff_zero_of_finRotate_invariant (by omega) (fun j => 0 < d j) hstep i
  by_cases hzero : 0 < d ⟨0,by omega⟩
  · exact Or.inl (fun i => (hall i).mpr hzero)
  · exact Or.inr (fun i => lt_of_le_of_ne
      (le_of_not_gt (fun hi => hzero ((hall i).mp hi))) (hd i))

end LinePackings
