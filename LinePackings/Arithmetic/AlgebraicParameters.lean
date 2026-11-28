module

public import LinePackings.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The isolated algebraic parameters for eight, nine and eleven lines

Each displayed polynomial changes sign across its prescribed rational interval.
Expansion about a smaller rational number has strictly positive nonconstant
coefficients, so the polynomial is strictly increasing throughout that interval.
No root, irreducibility, or numerical computation is assumed.
-/

public section

namespace LinePackings

theorem existsUnique_zero_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hmono : StrictMonoOn f (Set.Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃! x, a < x ∧ x < b ∧ f x = 0 := by
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
  have hax : a < x := lt_of_le_of_ne hx.1 (by
    intro heq
    subst x
    exact (ne_of_lt ha) hzero)
  have hxb : x < b := lt_of_le_of_ne hx.2 (by
    intro heq
    subst x
    exact (ne_of_gt hb) hzero)
  refine ⟨x, ⟨hax, hxb, hzero⟩, ?_⟩
  intro y hy
  exact hmono.injOn ⟨hy.1.le, hy.2.1.le⟩ hx (hy.2.2.trans hzero.symm)

private theorem polynomial8_shift (x : ℝ) :
    polynomial8 x = -7232975696343/3814697265625 +
      35436775921093/152587890625 * (x - 16/25) +
      13717330148792/6103515625 * (x - 16/25)^2 +
      2298009486128/244140625 * (x - 16/25)^3 +
      227387482562/9765625 * (x - 16/25)^4 +
      14548812882/390625 * (x - 16/25)^5 +
      608014768/15625 * (x - 16/25)^6 +
      15966392/625 * (x - 16/25)^7 +
      238253/25 * (x - 16/25)^8 + 1537 * (x - 16/25)^9 := by
  unfold polynomial8
  ring

theorem strictMonoOn_polynomial8 : StrictMonoOn polynomial8 (Set.Ici (16/25 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x - 16/25 := sub_nonneg.mpr hx
  rw [polynomial8_shift x, polynomial8_shift y]
  gcongr

private theorem polynomial9_shift (x : ℝ) :
    polynomial9 x = -15869/125000 + 33271/2500 * (x - 33/50) +
      1337/50 * (x - 33/50)^2 + 13 * (x - 33/50)^3 := by
  unfold polynomial9
  ring

theorem strictMonoOn_polynomial9 : StrictMonoOn polynomial9 (Set.Ici (33/50 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x - 33/50 := sub_nonneg.mpr hx
  rw [polynomial9_shift x, polynomial9_shift y]
  gcongr

private theorem polynomial11_shift (x : ℝ) :
    polynomial11 x = -50656942079/200000000000 +
      55698438053/1000000000 * (x - 71/100) +
      1267407043/4000000 * (x - 71/100)^2 +
      6773911/10000 * (x - 71/100)^3 +
      253123/400 * (x - 71/100)^4 +
      2213/10 * (x - 71/100)^5 + 5 * (x - 71/100)^6 := by
  unfold polynomial11
  ring

theorem strictMonoOn_polynomial11 : StrictMonoOn polynomial11 (Set.Ici (71/100 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x - 71/100 := sub_nonneg.mpr hx
  rw [polynomial11_shift x, polynomial11_shift y]
  gcongr

/-- The interval and polynomial are exactly those in the approved eight-line target. -/
theorem existsUnique_root8 : ∃! c : ℝ, IsRoot8 c := by
  apply existsUnique_zero_of_strictMonoOn (by norm_num)
    (show ContinuousOn polynomial8 _ from (by unfold polynomial8; fun_prop))
  · exact strictMonoOn_polynomial8.mono (by intro x hx; exact le_trans (by norm_num) hx.1)
  · norm_num [polynomial8]
  · norm_num [polynomial8]

/-- The interval and polynomial are exactly those in the approved nine-line target. -/
theorem existsUnique_root9 : ∃! c : ℝ, IsRoot9 c := by
  apply existsUnique_zero_of_strictMonoOn (by norm_num)
    (show ContinuousOn polynomial9 _ from (by unfold polynomial9; fun_prop))
  · exact strictMonoOn_polynomial9.mono (by intro x hx; exact le_trans (by norm_num) hx.1)
  · norm_num [polynomial9]
  · norm_num [polynomial9]

/-- The interval and polynomial are exactly those in the approved eleven-line target. -/
theorem existsUnique_root11 : ∃! c : ℝ, IsRoot11 c := by
  apply existsUnique_zero_of_strictMonoOn (by norm_num)
    (show ContinuousOn polynomial11 _ from (by unfold polynomial11; fun_prop))
  · exact strictMonoOn_polynomial11.mono (by intro x hx; exact le_trans (by norm_num) hx.1)
  · norm_num [polynomial11]
  · norm_num [polynomial11]

end LinePackings
