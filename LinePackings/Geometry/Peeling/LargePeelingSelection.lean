module

public import LinePackings.Geometry.Peeling.SelectedPeeling
public import LinePackings.Constructions
import LinePackings.Geometry.Contact.ContactPolygonPerimeter
import LinePackings.DimensionThree.Eleven.LocalIsolation
import LinePackings.DimensionThree.Ten.LocalFamily
import LinePackings.DimensionThree.Twelve.ContactGirth
import LinePackings.DimensionThree.Twelve.LocalIsolation
import Mathlib.Tactic.Linarith

/-! # From competitive packings on ten to twelve lines to the eight-sided census

Each selector retains the actual packing, its shortest antipodal walk and the signed
edges and ordered faces of the terminal disk obtained by cutting along that walk.
For ten lines the excluded set includes the whole closed family.
-/

public section

namespace LinePackings

abbrev TenPeelingCounterexample :=
  SelectedPeeling 10 8 coherence10
    {X | ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ)}

abbrev ElevenPeelingCounterexample (c : ℝ) :=
  SelectedPeeling 11 8 c {X | Congruent X (elevenLines c)}

abbrev TwelvePeelingCounterexample :=
  SelectedPeeling 12 8 coherence12 {X | Congruent X rhombicuboctahedralLines}

private theorem selected_of_competitive_nonmember {N : ℕ} (hN : 7 ≤ N)
    {r : ℝ} (hr : r ≤ 3 / 4) {K : Set (Configuration 3 N)} (hcompact : IsCompact K)
    (hopen : IsOpen ((Subtype.val : {X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ r} →
      Configuration 3 N) ⁻¹' K)) {X : Configuration 3 N} (hX : ∀ i, ‖X i‖ = 1)
    (hcompetitive : coherence X ≤ r) (hout : X ∉ K) : Nonempty (SelectedPeeling N 8 r K) :=
  exists_selected_peeling hN (by decide) (by linarith only [hr]) K hcompact hopen
    (fun P hp hc hs => contactFace_ncard_le_eight P hc hs (hp.trans hr))
    ⟨X, ⟨hX, hcompetitive⟩, hout⟩

theorem exists_ten_peeling_counterexample {X : Configuration 3 10}
    (hX : ∀ i, ‖X i‖ = 1) (hcompetitive : coherence X ≤ coherence10)
    (hout : ¬ ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ)) :
    Nonempty TenPeelingCounterexample :=
  selected_of_competitive_nonmember (by decide) (by linarith only [coherence10_bounds.2])
    isCompact_tenLines_family isOpen_competitive_ten_family hX hcompetitive hout

theorem exists_eleven_peeling_counterexample {c : ℝ} (hc : IsRoot11 c)
    {X : Configuration 3 11} (hX : ∀ i, ‖X i‖ = 1) (hcompetitive : coherence X ≤ c)
    (hout : ¬ Congruent X (elevenLines c)) : Nonempty (ElevenPeelingCounterexample c) :=
  selected_of_competitive_nonmember (by decide) (by linarith only [hc.2.1])
    (ElevenIsolation.isCompact_class hc) (ElevenIsolation.isOpen_competitive hc)
    hX hcompetitive hout

theorem exists_twelve_peeling_counterexample {X : Configuration 3 12}
    (hX : ∀ i, ‖X i‖ = 1) (hcompetitive : coherence X ≤ coherence12)
    (hout : ¬ Congruent X rhombicuboctahedralLines) : Nonempty TwelvePeelingCounterexample :=
  selected_of_competitive_nonmember (by decide) coherence12_lt_three_quarters.le
    (isCompact_congruent _ rhombicuboctahedralLines_unit)
    isOpen_competitive_congruent_rhombicuboctahedralLines hX hcompetitive hout

theorem TwelvePeelingCounterexample.length_ge_five (s : TwelvePeelingCounterexample) :
    5 ≤ s.walk.length :=
  five_le_lifted_antipodal_walk_length_of_twelve s.packing.property.1 s.walk

end LinePackings
