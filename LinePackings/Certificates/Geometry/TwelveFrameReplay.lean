module

public import LinePackings.Geometry.Gram.RankThreeFrameReplay
public import LinePackings.Geometry.Gram.RankThreeSplitChecks
public import LinePackings.Certificates.Geometry.SphericalStressOrientations
public import LinePackings.Certificates.Geometry.NearTwelve
public import LinePackings.Certificates.Geometry.CaseRealization
public import LinePackings.Certificates.Geometry.RotationDecode
public import LinePackings.Census.PackedRotationPatterns
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Closing a twelve-line Gram box by quantitative local isolation -/

@[expose] public section
namespace LinePackings.Certificates
open RationalBounds CircleEnclosures EnclosedFrame RankThreeGram Census LinePackings.Certificates.Map
open Census.PackedDisk

namespace Schur.Orientations

def rankThreeSigns {N : ℕ} (bits : ℕ) : Signs N := fun i j k =>
    if marks bits i j k false then some false
    else if marks bits i j k true then some true
    else none

theorem correctRankThreeSigns {N t : ℕ} (hn : N ≤ 12)
    {O : Orientations} (ok : O.check t = true) {X : Configuration 3 N} {o : Bool}
    (orient : Realizes true t (orientRows o (mapCoordinates X))) :
    CorrectSigns (rankThreeSigns (signBits O.entries O.length)) X := by
  let signs : Signs N := rankThreeSigns (signBits O.entries O.length)
  have horient : Realizes true t (mapCoordinates (fun i => signValue o • X i)) := by
    rw [← mapCoordinates_orientation] at orient
    cases o <;> simpa only [signValue, Bool.false_eq_true, ite_false, ite_true,
      one_smul, neg_one_smul, Pi.neg_def] using orient
  have sign {i j k : Fin N} {b : Bool} (h : signs i j k = some b) :
      0 < signValue b * (signValue o * tripleDet (X i) (X j) (X k)) := by
    have hit : marks (signBits O.entries O.length) i j k b = true := by
      unfold signs rankThreeSigns at h
      split at h
      · rename_i hmark
        obtain rfl := Option.some.inj h
        exact hmark
      · split at h
        · rename_i hmark
          obtain rfl := Option.some.inj h
          exact hmark
        · contradiction
    exact positive_of_derived_sign X horient (O.sound hn ok hit)
  change CorrectSigns signs X
  intro p q i j
  cases hi : signs p q i with
  | none => simp [productSign, hi, SignAllows]
  | some a =>
    cases hj : signs p q j with
    | none => simp [productSign, hi, hj, SignAllows]
    | some b =>
      have ha := sign hi
      have hb := sign hj
      cases o <;> cases a <;> cases b <;>
        simp only [productSign, hi, hj, signValue, Bool.xor_false, Bool.xor_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, one_mul,
          neg_one_mul, neg_neg, neg_pos, SignAllows] at ha hb ⊢ <;>
        first | exact mul_nonneg ha.le hb.le | exact mul_nonneg_of_nonpos_of_nonpos ha.le hb.le |
          exact mul_nonpos_of_nonneg_of_nonpos ha.le hb.le | exact mul_nonpos_of_nonpos_of_nonneg ha.le hb.le

end Schur.Orientations

namespace TwelveFrame

def seedIndex (i : Fin 3) : Fin 12 := ⟨i.val, i.isLt.trans_le (by decide)⟩

def savedBox (i : Fin 12) (k : Fin 3) : Interval :=
  ((ndLo nd12 i.val k.val : ℚ) / nd12.S1 - 2, (ndHi nd12 i.val k.val : ℚ) / nd12.S1 - 2)

theorem mem_savedBox (i : Fin 12) (k : Fin 3) : Mem (savedBox i k) (twelveFrame i k) := by
  have h := nearEnc_twelveFrame i.val (show i.val < nd12.n from i.isLt) k.val k.isLt
  rw [frameCoords_fin twelveFrame i k] at h
  have hs : (0 : ℝ) < nd12.S1 := by
    exact_mod_cast (show 0 < nd12.S1 from by decide +kernel)
  constructor
  · change (↑((ndLo nd12 i.val k.val : ℚ) / nd12.S1 - 2) : ℝ) ≤ twelveFrame i k
    push_cast
    have h' : (ndLo nd12 i.val k.val : ℝ) / nd12.S1 ≤ twelveFrame i k + 2 :=
      (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using h.1)
    linarith only [h']
  · change twelveFrame i k ≤ (↑((ndHi nd12 i.val k.val : ℚ) / nd12.S1 - 2) : ℝ)
    push_cast
    have h' : twelveFrame i k + 2 ≤ (ndHi nd12 i.val k.val : ℝ) / nd12.S1 :=
      (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using h.2)
    linarith only [h']

def difference (G : GramCertificates.Box 12) (i : Fin 12) (k : Fin 3) : Interval :=
  subInterval (coordinateBox seedIndex G i k) (savedBox i k)

def check (p : FrameRelabel 12) (b : GramCertificates.Box 12) : Bool :=
  let G := p.relabelGram b
  decide (0 < (seedAxis G seedIndex).1 ∧ 0 < (seedRadicand G seedIndex).1 ∧
    0 < (seedHeight seedIndex G).1 ∧ ∀ (i : Fin 12) (k : Fin 3),
      -(1/1900 : ℚ) ≤ (difference G i k).1 ∧ (difference G i k).2 ≤ 1/1900)

theorem congruent_of_check {X : Configuration 3 12} (hX : IsLinePacking X)
    (hcap : coherence X ≤ coherence12) {b : GramCertificates.Box 12}
    (hb : b.Mem X (coherence X)) (p : FrameRelabel 12) (h : check p b = true) :
    Congruent X rhombicuboctahedralLines := by
  let Y : Configuration 3 12 := fun i => signValue (p.switches i) • X (p.permutation i)
  let G := p.relabelGram b
  have hY : Congruent X Y := (congruent_reindex _ _).trans
    (congruent_signs _ _ (fun i => signValue_unit (p.switches i)))
  have hpack := isLinePacking_of_coherence_lt_one Y (hY.unit_norm hX.1)
    (hY.coherence_eq ▸ hX.coherence_lt_one)
  unfold check at h
  obtain ⟨h1, h2, h3, hdata⟩ := of_decide_eq_true h
  obtain ⟨Q, hQ, _, _, _, hbox⟩ := exists_normalized (e := seedIndex)
    (fun _ _ he => Fin.ext (congrArg (fun v : Fin 12 => v.val) he))
    hpack (p.mem_relabelGram hb) h1 h2 h3
  have hnear (i : Fin 12) (k : Fin 3) : |Q i k - twelveFrame i k| ≤ (1/1900 : ℝ) := by
    have hd := mem_subInterval (hbox i k) (mem_savedBox i k)
    have he := hdata i k
    have hlo := (Rat.cast_le (K := ℝ)).mpr he.1
    have hhi := (Rat.cast_le (K := ℝ)).mpr he.2
    push_cast at hlo hhi
    exact abs_le.mpr ⟨hlo.trans hd.1, hd.2.trans hhi⟩
  obtain ⟨V, hV, hdist⟩ := transport_displacement congruent_frame.symm Q
  have hflat : ‖flattenConfiguration (Q-twelveFrame)‖ ≤ (1/1900 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/1900)).mpr
    intro k
    simpa only [Real.norm_eq_abs, flattenConfiguration, Pi.sub_apply, PiLp.sub_apply] using hnear k.1 k.2
  have he := displacementEnergy_le_flatten_norm_sq (Q-twelveFrame)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/1900)).mpr hflat
  norm_num only [Nat.cast_ofNat] at he
  have hclose : displacementEnergy (V-rhombicuboctahedralLines) < (1/100000 : ℝ) := by
    change displacementEnergy (V-rhombicuboctahedralLines) = displacementEnergy (Q-twelveFrame) at hdist
    rw [hdist]
    exact (he.trans (mul_le_mul_of_nonneg_left hs (by norm_num))).trans_lt (by norm_num)
  have hXV := hY.trans (hQ.trans hV)
  exact hXV.trans (rhombicuboctahedral_local_isolation V
    (hXV.unit_norm hX.1) (hXV.coherence_eq ▸ hcap) hclose)

def finish (placements : List (FrameRelabel 12)) (b : ScaledIntervals.Bounds) (g : Grid 12) : Bool :=
  placements.any fun p => check p (asBox b g)

/-- Every successful branch has the same effect on the actual selected
packing. An empty Gram box is impossible, and a frame box proves congruence. -/
theorem congruent_of_packed_tree {cap index : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : Census.PackedDisk.PS} {tab : List ℕ}
    (he : Census.PackedDiskBridge.SameLeaf s.leaf.state l)
    (hm : Census.PackedDisk.LeafIsoAt tab s.walk.length l index)
    (code : RotationCode) (rotation : checkRotation 12 (PackedDisk.entry tab index) (code.entry 12) = true)
    (geometry : GeometryTables.extra (by decide : 0 < 12) (PackedDisk.entry tab index)
      (code.entry 12) .oriented = true)
    (O : Schur.Orientations) (orientations : O.check (PackedDisk.entry tab index) = true)
    (bits : ℕ) (signs : Schur.signBits O.entries O.length = bits)
    (cuts : List (AngleCut 12)) (cutsValid : ∀ a ∈ cuts, a.Valid (code.entry 12))
    (placements : List (FrameRelabel 12)) (tree : CoherenceTree 12) (bounds : ScaledIntervals.Bounds)
    (contains : Contains bounds (coherence s.packing.val))
    (checked : tree.withAngles (PackedGram.pattern code.edges) (Schur.Orientations.rankThreeSigns bits)
      cuts (finish placements) bounds = true) :
    Congruent s.packing.val rhombicuboctahedralLines := by
  have hc := twelve_coherence_gt_181_div_250 _ s.packing.property.1
  have hp := (by norm_num : (0 : ℝ) < 181/250).trans hc
  obtain ⟨w, _, hw⟩ := s.exists_packedRotationMatch le_rfl hp he hm rotation
  obtain ⟨hd, hf⟩ := checkRotation_sound rotation
  obtain ⟨sectors, joins⟩ := Bool.and_eq_true_iff.mp geometry
  obtain ⟨reverse, hreal⟩ := exists_oriented_realization_of_match (nc := true) s hw hd hp le_rfl sectors hf joins
  have signed := signs ▸ O.correctRankThreeSigns le_rfl orientations hreal
  have hcong := s.congruent_inRotation w
  by_contra hnot
  refine tree.false_of_withAngles s hw (funext fun i => funext fun j => code.entry_pattern i j)
    signed cutsValid ?_ contains checked
  intro b g hc hg hpass
  obtain ⟨p, _, hframe⟩ := List.any_eq_true.mp hpass
  have hpack := (s.rotation_facts hw).1
  exact hnot (hcong.trans (congruent_of_check hpack (hcong.coherence_eq ▸ s.competitive)
    (show (asBox b g).Mem _ _ from ⟨hcong.coherence_eq ▸ hc, hg⟩) p hframe))

end TwelveFrame

theorem tree_checkTo_split_of {N : ℕ} {s : Signs N} {finish : Grid N → Bool} {g : Grid N}
    {n w : ℕ} {i j : Fin N} {m : ℤ} {left right : Tree N}
    (hl : left.checkTo s finish (splitChild s g n w i j m false) = true)
    (hr : right.checkTo s finish (splitChild s g n w i j m true) = true) :
    (Tree.split n w i j m left right).checkTo s finish g = true := by
  cases h : run s n w g with
  | none => simp only [Tree.checkTo, h]
  | some a =>
    simpa only [Tree.checkTo, h, Bool.and_eq_true_iff] using (show
        left.checkTo s finish (assign a i j (a[i.val][j.val].1,m)) = true ∧
        right.checkTo s finish (assign a i j (m,a[i.val][j.val].2)) = true from by
      simpa only [splitChild, h, Option.getD_some, Bool.false_eq_true, ite_false, ite_true] using And.intro hl hr)

end LinePackings.Certificates
