module

public import LinePackings.Geometry.Gram.RankThreeRotations
public import LinePackings.Geometry.RotationAngleBounds
import Mathlib.Algebra.Order.Floor.Ring

/-! # Starting rank-three replay from the scalar bounds of the matched rotation -/

@[expose] public section
namespace LinePackings.RankThreeGram
open Census ScaledIntervals RationalBounds
variable {N cap : ℕ}

inductive AngleCut (N : ℕ) where
  | sector (row : RotationSector N)
  | fan (row : AngleFan N)

def AngleCut.Valid (e : CatalogueRotation N) : AngleCut N → Prop
  | .sector row => row.Valid e
  | .fan row => row.Valid e

instance angleCutDecidableValid (e : CatalogueRotation N) (a : AngleCut N) : Decidable (a.Valid e) := by
  cases a <;> unfold AngleCut.Valid <;> infer_instance

def AngleCut.ends : AngleCut N → LiftedVertex N × LiftedVertex N
  | .sector row => (decodeRotationVertex (row.neighbors.getD 0 row.center),
      decodeRotationVertex (row.neighbors.getD row.target row.center))
  | .fan f => (f.labels 1,f.labels 3)

def AngleCut.window (I : Interval) : AngleCut N → Interval
  | .sector row => row.interval I
  | .fan _ => (contactFanValue I.1 2,contactFanValue I.2 2)

def roundWindow (s : Interval) : ScaledIntervals.Bounds := (⌊s.1*(scale:ℚ)⌋,⌈s.2*(scale:ℚ)⌉)

theorem contains_roundWindow {I : Interval} {x : ℝ} (h : Mem I x) : Contains (roundWindow I) x := by
  apply RationalBounds.weaken h
  · change (⌊I.1 * (scale:ℚ)⌋ : ℤ) / (scale:ℚ) ≤ I.1
    exact (div_le_iff₀ (by decide : (0:ℚ) < scale)).mpr (Int.floor_le _)
  · change I.2 ≤ (⌈I.2 * (scale:ℚ)⌉ : ℤ) / (scale:ℚ)
    exact (le_div_iff₀ (by decide : (0:ℚ) < scale)).mpr (Int.le_ceil _)

def AngleCut.apply (I : ScaledIntervals.Bounds) (g : Grid N) (cut : AngleCut N) : Grid N :=
  let (a,b) := cut.ends
  let h := roundWindow (GramCertificates.signedInterval (a.2.xor b.2) (cut.window (interval I)))
  assign g a.1 b.1 (inter g[a.1.val][b.1.val] h)

theorem AngleCut.models_apply {r : ℝ} {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N} (hm : w.Matches e s.walk.length s.leaf.state)
    {I : ScaledIntervals.Bounds} (hlo : 3/5 ≤ (interval I).1) (hc : Contains I (coherence s.packing.val))
    (cut : AngleCut N) (hv : cut.Valid e) {g : Grid N} (hg : Models g (s.inRotation w)) :
    Models (cut.apply I g) (s.inRotation w) := by
  let X := s.inRotation w
  have hl : (3/5:ℝ) ≤ ((interval I).1:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hlo
  have hp : 0 < coherence s.packing.val := (by norm_num : (0:ℝ) < 3/5).trans_le (hl.trans hc.1)
  apply models_assign hg
  apply contains_inter (hg _ _)
  apply contains_roundWindow
  cases cut with
  | sector row => exact row.product_mem s.leaf hp s.stars hm hv hlo hc
  | fan f =>
    obtain ⟨hx,hco,he,_⟩ := s.rotation_facts hm
    have h := (f.metric hv hx (hco ▸ hp) he).1
    rw [hco] at h
    have hh : Mem (contactFanValue (interval I).1 2,contactFanValue (interval I).2 2)
        (inner ℝ (liftedPoint X (f.labels 1)) (liftedPoint X (f.labels 3))) := by
      rw [h]
      exact ⟨by simpa only [ratCast_contactFanValue] using contactFanValue_mono hl hc.1 2,
        by simpa only [ratCast_contactFanValue] using contactFanValue_mono (hl.trans hc.1) hc.2 2⟩
    have hs := GramCertificates.mem_signedInterval ((f.labels 1).2.xor (f.labels 3).2) hh
    rw [RotationSector.inner_liftedPoint_signs] at hs
    exact hs

def angleStart (p : ScaledGramReplay.Pattern N) (cuts : List (AngleCut N)) (b : ScaledIntervals.Bounds) : Grid N :=
  if 3/5 ≤ (interval b).1 then cuts.foldl (AngleCut.apply b) (start p b) else start p b

theorem models_angleStart {r : ℝ} {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N} (hm : w.Matches e s.walk.length s.leaf.state)
    {p : ScaledGramReplay.Pattern N} (he : e.pattern = p) {b : ScaledIntervals.Bounds} (hb : Contains b (coherence s.packing.val))
    {cuts : List (AngleCut N)} (hv : ∀ a ∈ cuts, a.Valid e) : Models (angleStart p cuts b) (s.inRotation w) := by
  obtain ⟨hx,hco,hr,_⟩ := s.rotation_facts hm
  have hg := models_start hx.1 (he ▸ hr) (hco ▸ hb)
  unfold angleStart
  split
  next hlo =>
    generalize hs : start p b = g at hg ⊢
    clear hs
    induction cuts generalizing g with
    | nil => exact hg
    | cons cut rest ih =>
      apply ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))
      exact cut.models_apply s hm hlo hb (hv cut (List.mem_cons_self ..)) hg
  next => exact hg

def Tree.checkTo (s : Signs N) (finish : Grid N → Bool) : Tree N → Grid N → Bool
  | .close n w, g => (run s n w g).elim true finish
  | .split n w i j m l r, g => match run s n w g with
    | none => true
    | some a => l.checkTo s finish (assign a i j (a[i.val][j.val].1,m)) &&
        r.checkTo s finish (assign a i j (m,a[i.val][j.val].2))

theorem Tree.false_of_checkTo {s : Signs N} {X : Configuration 3 N} (hu : ∀ i, ‖X i‖ = 1)
    (hs : CorrectSigns s X) {finish : Grid N → Bool}
    (hf : ∀ g, Models g X → finish g = true → False) (t : Tree N) {g : Grid N}
    (hg : Models g X) (ht : t.checkTo s finish g = true) : False := by
  induction t generalizing g with
  | close n w =>
    obtain ⟨a,ha,ham⟩ := run_sound hu hs n w hg
    exact hf _ ham (by simpa only [Tree.checkTo,ha,Option.elim_some] using ht)
  | split n w i j m l r ihl ihr =>
    obtain ⟨a,ha,ham⟩ := run_sound hu hs n w hg
    simp only [Tree.checkTo,ha,Bool.and_eq_true_iff] at ht
    rcases le_total (inner ℝ (X i) (X j)) (value m : ℝ) with h | h
    · exact ihl (models_assign (i := i) (j := j) (a := (a[i.val][j.val].1,m)) ham ⟨(ham i j).1,h⟩) ht.1
    · exact ihr (models_assign (i := i) (j := j) (a := (m,a[i.val][j.val].2)) ham ⟨h,(ham i j).2⟩) ht.2

def CoherenceTree.withAngles (p : ScaledGramReplay.Pattern N) (s : Signs N) (cuts : List (AngleCut N))
    (finish : ScaledIntervals.Bounds → Grid N → Bool) : CoherenceTree N → ScaledIntervals.Bounds → Bool
  | .box t, b => t.checkTo s (finish b) (angleStart p cuts b)
  | .split m l r, b => l.withAngles p s cuts finish (b.1,m) && r.withAngles p s cuts finish (m,b.2)

theorem CoherenceTree.false_of_withAngles {r : ℝ} {K : Set (Configuration 3 N)} (chosen : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N} (hm : w.Matches e chosen.walk.length chosen.leaf.state)
    {p : ScaledGramReplay.Pattern N} (he : e.pattern = p) {signs : Signs N} (hs : CorrectSigns signs (chosen.inRotation w))
    {cuts : List (AngleCut N)} (hv : ∀ a ∈ cuts, a.Valid e) {finish : ScaledIntervals.Bounds → Grid N → Bool}
    (hfinish : ∀ b g, Contains b (coherence chosen.packing.val) → Models g (chosen.inRotation w) → finish b g = true → False)
    (t : CoherenceTree N) {b : ScaledIntervals.Bounds} (hb : Contains b (coherence chosen.packing.val))
    (ht : t.withAngles p signs cuts finish b = true) : False := by
  induction t generalizing b with
  | box t =>
    exact t.false_of_checkTo (chosen.rotation_facts hm).1.1 hs (fun g hg => hfinish b g hb hg)
      (models_angleStart chosen hm he hb hv) ht
  | split m l r ihl ihr =>
    simp only [CoherenceTree.withAngles,Bool.and_eq_true_iff] at ht
    rcases le_total (coherence chosen.packing.val) (value m : ℝ) with h | h
    · exact ihl (b := (b.1,m)) ⟨hb.1,h⟩ ht.1
    · exact ihr (b := (m,b.2)) ⟨h,hb.2⟩ ht.2

end LinePackings.RankThreeGram
