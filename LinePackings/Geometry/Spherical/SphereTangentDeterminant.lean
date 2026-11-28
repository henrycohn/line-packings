module

public import LinePackings.Geometry.SpatialDeterminant
public import LinePackings.Geometry.Contact.ContactTangentDirections
public import LinePackings.Geometry.PositivePairSectors
import Mathlib.Tactic.FinCases

/-! # Outward determinant on the full tangent plane

An independent tangent pair together with its unit pole is an ambient basis.
The ambient determinant therefore detects tangent independence, and every
tangent vector has coordinates in such a pair.
-/

public section

namespace LinePackings

theorem tripleDet_ne_zero_of_tangent_linearIndependent
    (p : UnitSphere (Space 3)) {a b : sphereTangentPlane p}
    (hli : LinearIndependent ℝ ![a,b]) : tripleDet p.val a.val b.val ≠ 0 := by
  apply tripleDet_ne_zero_of_linearIndependent
  apply linearIndependent_finCons.mpr
  constructor
  · have h := hli.map' (sphereTangentPlane p).subtype (Submodule.ker_subtype _)
    have hvec : (sphereTangentPlane p).subtype ∘ ![a,b] = ![a.val,b.val] := by
      funext i
      fin_cases i <;> rfl
    rwa [hvec] at h
  · have hsub : Submodule.span ℝ (Set.range ![a.val,b.val]) ≤ sphereTangentPlane p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact a.property
      · exact b.property
    intro hp
    have hzero := (mem_sphereTangentPlane p p.val).mp (hsub hp)
    rw [real_inner_self_eq_norm_sq,unitSphere_norm,one_pow] at hzero
    exact one_ne_zero hzero

theorem tangent_linearIndependent_of_tripleDet_ne_zero
    (p : UnitSphere (Space 3)) {a b : sphereTangentPlane p}
    (hdet : tripleDet p.val a.val b.val ≠ 0) : LinearIndependent ℝ ![a,b] := by
  have ha : a ≠ 0 := by
    intro h
    have hval : a.val = 0 := congrArg Subtype.val h
    apply hdet
    rw [hval,tripleDet_cyclic,tripleDet_cyclic]
    exact (tripleDetForm b.val p.val).map_zero
  apply (LinearIndependent.pair_iff' ha).mpr
  intro t ht
  have hval : b.val = t • a.val := (congrArg Subtype.val ht).symm
  apply hdet
  rw [hval,tripleDet_smul_right,tripleDet_self_right,mul_zero]

theorem exists_tangent_pair_coordinates (p : UnitSphere (Space 3))
    {a b : sphereTangentPlane p} (hli : LinearIndependent ℝ ![a,b])
    (c : sphereTangentPlane p) : ∃ s t : ℝ, c = s • a+t • b := by
  obtain ⟨U,hU,_,_⟩ := exists_pair_coefficient_homeomorph (finrank_sphereTangentPlane p) hli
  obtain ⟨w,rfl⟩ := U.surjective c
  exact ⟨w 0,w 1,hU w⟩

end LinePackings
