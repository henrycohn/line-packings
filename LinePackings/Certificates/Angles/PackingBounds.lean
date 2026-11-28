module

public import LinePackings.Certificates.Angles.LocalSystem
public import LinePackings.Certificates.Angles.Bounds
public import LinePackings.Certificates.Cases.LocalAngleRows
public import LinePackings.Certificates.Geometry.RotationDartCheck
public import LinePackings.Constructions
import LinePackings.Certificates.Geometry.Perimeter
import LinePackings.DimensionThree.Ten.CoherenceBound
import LinePackings.DimensionThree.Eleven.CoherenceBound
import LinePackings.DimensionThree.Twelve.CoherenceBound

/-! # Local angle certificates applied on ten-, eleven-, and twelve-line packings -/

public section
namespace LinePackings.Certificates.PackedCorners
open LinePackings.Certificates.Map LinePackings.Certificates.Angles Census

private theorem ten_upper : coherence10 < 686141/1000000 := by
  have h : Real.sqrt 33 < (5744564/1000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold coherence10
  linarith only [h]

theorem ten_impossible {cap : ℕ} {K : Set (Configuration 3 10)} (s : SelectedPeeling 10 cap coherence10 K) {w : RotationWitness 10}
    {t : ℕ} {e : CatalogueRotation 10} (hm : w.Matches e s.walk.length s.leaf.state)
    (hv : verticesOk (by decide) t e = true) {fs : List (List ℕ)}
    (ho : FaceOrbits t fs) (hf : checkFaceStarts (by decide) t e fs = true) (h : LocallyInfeasible par10 t) : False := by
  have hl := ten_coherence_gt_13_div_20 s.packing.val s.packing.property.1
  exact h ⟨_,_,localSystem s hm (lt_trans (by norm_num) hl) hv ho hf par10_ok (by decide +kernel)
    (by norm_num) hl.le (s.competitive.trans ten_upper.le)⟩

theorem eleven_impossible {cap : ℕ} {K : Set (Configuration 3 11)} {c : ℝ} (hr : IsRoot11 c)
    (s : SelectedPeeling 11 cap c K)
    {w : RotationWitness 11} {t : ℕ} {e : CatalogueRotation 11}
    (hm : w.Matches e s.walk.length s.leaf.state) (hv : verticesOk (by decide) t e = true)
    {fs : List (List ℕ)} (ho : FaceOrbits t fs) (hf : checkFaceStarts (by decide) t e fs = true)
    (h : LocallyInfeasible par11 t) : False := by
  have hl := eleven_coherence_gt_69_div_100 s.packing.val s.packing.property.1
  exact h ⟨_,_,localSystem s hm (lt_trans (by norm_num) hl) hv ho hf par11_ok (by decide +kernel)
    (by norm_num) hl.le (s.competitive.trans hr.2.1.le)⟩

theorem eleven_four_impossible {cap : ℕ} {K : Set (Configuration 3 11)} {c : ℝ}
    (s : SelectedPeeling 11 cap c K)
    {w : RotationWitness 11} {t : ℕ} {e : CatalogueRotation 11}
    (hm : w.Matches e s.walk.length s.leaf.state) (hd : PackedDartsAgree 11 t e)
    (hcycle : NegCycle4 t) (hv : verticesOk (by decide) t e = true)
    {fs : List (List ℕ)} (ho : FaceOrbits t fs) (hf : checkFaceStarts (by decide) t e fs = true)
    (h : LocallyInfeasible par11c t) : False := by
  have hl := eleven_coherence_gt_69_div_100 s.packing.val s.packing.property.1
  have hc := lt_trans (by norm_num : (0:ℝ) < 69/100) hl
  have hs := s.sq_le_half_of_negCycle4 hm hd hc hcycle
  have hu : coherence s.packing.val ≤ 707107/1000000 := by
    apply (sq_le_sq₀ hc.le (by norm_num : (0:ℝ) ≤ 707107/1000000)).mp
    exact hs.trans (by norm_num)
  exact h ⟨_,_,localSystem s hm hc hv ho hf par11c_ok (by decide +kernel) (by norm_num) hl.le hu⟩

theorem twelve_impossible {cap : ℕ} {K : Set (Configuration 3 12)} (s : SelectedPeeling 12 cap coherence12 K) {w : RotationWitness 12}
    {t : ℕ} {e : CatalogueRotation 12} (hm : w.Matches e s.walk.length s.leaf.state)
    (hv : verticesOk (by decide) t e = true) {fs : List (List ℕ)}
    (ho : FaceOrbits t fs) (hf : checkFaceStarts (by decide) t e fs = true) (h : LocallyInfeasible par12 t) : False := by
  have hl := twelve_coherence_gt_181_div_250 s.packing.val s.packing.property.1
  exact h ⟨_,_,localSystem s hm (lt_trans (by norm_num) hl) hv ho hf par12_ok (by decide +kernel)
    (by norm_num) hl.le s.competitive⟩

end LinePackings.Certificates.PackedCorners
