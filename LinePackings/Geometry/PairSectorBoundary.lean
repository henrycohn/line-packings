module

public import LinePackings.Geometry.PositivePairSectors
public import LinePackings.Geometry.NonnegativeRays

/-! # The two boundary rays of an independent positive pair sector

Subtracting the positive sector from the nonnegative pair cone leaves
exactly the two individual nonnegative rays, including the origin.
-/

public section

namespace LinePackings

theorem coneHull_pair_sdiff_positivePairSector {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q : E} (hli : LinearIndependent ℝ ![p,q]) :
    (PointedCone.hull ℝ ({p,q} : Set E) : Set E) \ positivePairSector p q = nonnegativeRayUnion ({p,q} : Set E) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hnot⟩
    obtain ⟨a,b,ha,hb,heq⟩ := mem_coneHull_pair.mp hx
    by_cases ha0 : a = 0
    · exact ⟨q,Set.mem_insert_of_mem _ (Set.mem_singleton q),b,hb,by
        simpa only [ha0,zero_smul,zero_add] using heq⟩
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb0 : b = 0 := le_antisymm
        (le_of_not_gt (fun hpos => hnot ⟨a,b,hapos,hpos,heq⟩)) hb
      exact ⟨p,Set.mem_insert p _,a,ha,by simpa only [hb0,zero_smul,add_zero] using heq⟩
  · rintro x ⟨r,hr,t,ht,rfl⟩
    refine ⟨PointedCone.smul_mem _ ht (PointedCone.subset_hull (R := ℝ) hr),?_⟩
    rintro ⟨a,b,ha,hb,heq⟩
    rcases hr with hr | hr
    · subst r
      have hcoeff := hli.eq_of_pair (show a • p+b • q = t • p+0 • q by
        simpa only [zero_smul,add_zero] using heq)
      exact (ne_of_gt hb) hcoeff.2
    · have hrq : r = q := hr
      subst r
      have hcoeff := hli.eq_of_pair (show a • p+b • q = 0 • p+t • q by
        simpa only [zero_smul,zero_add] using heq)
      exact (ne_of_gt ha) hcoeff.1

theorem frontier_positivePairSector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) {p q : V} (hli : LinearIndependent ℝ ![p,q]) :
    frontier (positivePairSector p q) = nonnegativeRayUnion ({p,q} : Set V) := by
  rw [frontier,closure_positivePairSector hdim hli,(isOpen_positivePairSector hdim hli).interior_eq]
  exact coneHull_pair_sdiff_positivePairSector hli

end LinePackings
