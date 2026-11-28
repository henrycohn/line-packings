module

public import LinePackings.DimensionThree.Nine.CatalogueExclusions
public import LinePackings.DimensionThree.Nine.RingMotion.Exclusion

/-! # All 1,048 nine-line catalogue cases on the selected packing -/

public section
namespace LinePackings
open Census

theorem NinePeelingCounterexample.no_match {r : ℝ} (s : NinePeelingCounterexample r) (hr : IsRoot9 r)
    {w : RotationWitness 9} {i : Fin NineCatalogue.size}
    (hm : w.Matches (NineCatalogue.entry i) s.walk.length s.leaf.state) : False := by
  have hi := NineCatalogueExclusions.matched_index_eq_1020 s hr hm
  obtain rfl : i = ⟨1020,by decide⟩ := Fin.ext hi
  exact NineRingMotion.impossible s hr hm

end LinePackings
