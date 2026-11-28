module

public import LinePackings.Geometry.Gram.RankThreeAngleReplay
public import LinePackings.Geometry.Contact.SimultaneousContactMotion
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Strict contact descent from an enclosed Gram matrix -/

@[expose] public section
namespace LinePackings.RankThreeGram
open ScaledIntervals
variable {N : ℕ}

def sumBounds : (n : ℕ) → (Fin n → Bounds) → Bounds
  | 0,_ => point 0
  | n+1,f => add (f 0) (sumBounds n fun i => f i.succ)

private theorem contains_sum (n : ℕ) (f : Fin n → Bounds) (x : Fin n → ℝ) (h : ∀ i, Contains (f i) (x i)) :
    Contains (sumBounds n f) (∑ i, x i) := by
  induction n with
  | zero => simp [sumBounds,Contains,interval_point,RationalBounds.Mem]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simpa only [sumBounds,Contains,interval_add] using RationalBounds.mem_addInterval (h 0)
      (ih (fun i => f i.succ) (fun i => x i.succ) (fun i => h i.succ))

/-- Each row gives the coefficients of an ambient velocity in the packing's own vectors.
Projection onto the unit spheres is built into the derivative. -/
structure Motion (N : ℕ) where
  coefficient : Fin N → Fin N → ℤ

def signedBound (s : Bool) (I : Bounds) : Bounds := if s then neg I else I

private theorem contains_signedBound {I : Bounds} {x : ℝ} (h : Contains I x) (s : Bool) :
    Contains (signedBound s I) (signValue s*x) := by
  cases s
  · simpa only [signedBound,Bool.false_eq_true,ite_false,signValue,one_mul] using h
  · simpa [signedBound,Contains,interval_neg,signValue] using RationalBounds.mem_negInterval h

def Motion.side (v : Motion N) (g : Grid N) (s : Bool) (i j : Fin N) : Bounds :=
  sumBounds N fun k => mul (point (v.coefficient i k)) (sub (signedBound s g[k.val][j.val])
    (mul (signedBound s g[i.val][j.val]) g[k.val][i.val]))

noncomputable def Motion.ambient (v : Motion N) (X : Configuration 3 N) (i : Fin N) : Space 3 :=
  ∑ k : Fin N, (v.coefficient i k : ℝ) • X k

noncomputable def Motion.tangent (v : Motion N) (X : Configuration 3 N) (i : Fin N) : Space 3 :=
  v.ambient X i - inner ℝ (v.ambient X i) (X i) • X i

private theorem Motion.mem_side (v : Motion N) {g : Grid N} {X : Configuration 3 N}
    (hg : Models g X) (s : Bool) (i j : Fin N) :
    Contains (v.side g s i j) (signValue s*inner ℝ (v.tangent X i) (X j)) := by
  let f (k : Fin N) : ℝ := (v.coefficient i k : ℝ) *
    (signValue s*inner ℝ (X k) (X j) -
      (signValue s*inner ℝ (X i) (X j))*inner ℝ (X k) (X i))
  have h (k : Fin N) : Contains (mul (point (v.coefficient i k)) (sub (signedBound s g[k.val][j.val])
      (mul (signedBound s g[i.val][j.val]) g[k.val][i.val]))) (f k) := by
    have hc : Contains (point (v.coefficient i k)) (v.coefficient i k : ℝ) := by
      simp [Contains,interval_point,RationalBounds.Mem]
    classical
    exact (show Contains (mul (point (v.coefficient i k)) (sub (signedBound s g[k.val][j.val])
      (mul (signedBound s g[i.val][j.val]) g[k.val][i.val]))) (f k) from by
        simpa only [Contains,interval_mul,interval_sub,f] using
          RationalBounds.mem_mulInterval hc (RationalBounds.mem_subInterval (contains_signedBound (hg k j) s)
            (RationalBounds.mem_mulInterval (contains_signedBound (hg i j) s) (hg k i))))
  have he : ∑ k, f k = signValue s * inner ℝ (v.tangent X i) (X j) := by
    simp only [tangent,ambient,inner_sub_left,real_inner_smul_left,sum_inner]
    calc
      _ = ∑ k, (signValue s*((v.coefficient i k : ℝ)*inner ℝ (X k) (X j)) -
          (signValue s*inner ℝ (X i) (X j))*((v.coefficient i k : ℝ)*inner ℝ (X k) (X i))) := by
        apply Finset.sum_congr rfl
        intro k _
        unfold f
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]; ring
  rw [← he]
  exact contains_sum N _ f h

def Motion.check (v : Motion N) (p : ScaledGramReplay.Pattern N) (g : Grid N) : Bool :=
  (List.finRange N).all fun i => (List.finRange N).all fun j =>
    match p i j with
    | none => true
    | some s => decide ((add (v.side g s i j) (v.side g s j i)).2 < 0)

theorem Motion.not_local_min (v : Motion N) {p : ScaledGramReplay.Pattern N} {g : Grid N}
    {X : Configuration 3 N} (hu : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (hr : RealizesSignedGraph X (coherence X) p) (hg : Models g X) (hv : v.check p g = true) :
    ¬IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} X := by
  apply not_isLocalMinOn_coherence_of_strict_contact_derivatives hu hc (v.tangent X)
  · intro i
    simp only [tangent,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
    rw [real_inner_comm (X i),sub_self]
  · intro i j hij hcontact
    have h := hr i j hij
    cases hp : p i j with
    | none =>
      rw [hp] at h
      exact (h.ne hcontact).elim
    | some s =>
      rw [hp] at h
      have ha : inner ℝ (X i) (X j) = signValue s*coherence X := by
        cases s <;> simpa [SignedEntry,signValue,gram,Matrix.gram_apply] using h
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hv i (List.mem_finRange _)) j (List.mem_finRange _)
      rw [hp] at hh
      have hz : (add (v.side g s i j) (v.side g s j i)).2 < 0 := of_decide_eq_true hh
      have hm := RationalBounds.mem_addInterval (v.mem_side hg s i j) (v.mem_side hg s j i)
      rw [← interval_add] at hm
      have hrat : value (add (v.side g s i j) (v.side g s j i)).2 < 0 := value_zero ▸ value_lt.mpr hz
      have bound : ((value (add (v.side g s i j) (v.side g s j i)).2 : ℚ) : ℝ) < 0 := by
        simpa only [Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).mpr hrat
      have hs := hm.2.trans_lt bound
      rw [real_inner_comm (X i) (v.tangent X j),← mul_add] at hs
      rw [ha,mul_comm (signValue s),mul_assoc]
      exact mul_neg_of_pos_of_neg hc hs

/-- Signed integer coefficients in little-endian 22-bit fields. -/
def Motion.ofRows (N : ℕ) (rows : Array ℕ) : Motion N where
  coefficient i k :=
    let w := ((rows[i.val]?.getD 0) >>> (22*k.val)) % 4194304
    if w%2 = 1 then -(w/2 : ℕ) else (w/2 : ℕ)

structure MotionPlan (N : ℕ) extends RotationProof N where
  cuts : List (AngleCut N)
  motions : List (Motion N)

def MotionPlan.Valid (p : MotionPlan N) (e : Census.CatalogueRotation N) (b : Bounds) : Prop :=
  (∀ i j : Fin N, e.pattern i j = PackedGram.pattern p.edges i j) ∧
  e.checkFaceConnectivity p.joins = true ∧ SidesValid e p.sides ∧
  (∀ a ∈ p.cuts, a.Valid e) ∧
  p.tree.withAngles (PackedGram.pattern p.edges) (encodedSigns p.sides) p.cuts
    (fun _ g => p.motions.any (fun m => m.check (PackedGram.pattern p.edges) g)) b = true

instance MotionPlan.decidableValid (p : MotionPlan N) (e : Census.CatalogueRotation N) (b : Bounds) :
    Decidable (p.Valid e b) := by unfold MotionPlan.Valid; infer_instance

theorem MotionPlan.impossible {cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : Census.RotationWitness N} {e : Census.CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (p : MotionPlan N)
    {b : Bounds} (hc : Contains b (coherence s.packing.val)) (hpos : 0 < coherence s.packing.val)
    (hv : p.Valid e b) : False := by
  obtain ⟨he,hjoin,hs,hcuts,hcheck⟩ := hv
  obtain ⟨n,hh⟩ := s.leaf.exists_rotation_face_sides hpos s.stars hm hjoin
  have hpat := funext (fun i => funext (he i))
  apply p.tree.false_of_withAngles s hm hpat (encoded_signs_correct hh hs) hcuts _ hc hcheck
  intro _ g _ hg hleaf
  obtain ⟨m,_,h⟩ := List.any_eq_true.mp hleaf
  obtain ⟨hu,hco,hr,_,hmin⟩ := s.rotation_facts hm
  exact m.not_local_min hu.1 (hco ▸ hpos) (hpat ▸ hr) hg h hmin

theorem CoherenceTree.withAngles_split_of {p : ScaledGramReplay.Pattern N} {s : Signs N}
    {cuts : List (AngleCut N)} {finish : Bounds → Grid N → Bool} {l r : CoherenceTree N}
    {m : ℤ} {b : Bounds} (hl : l.withAngles p s cuts finish (b.1,m) = true)
    (hr : r.withAngles p s cuts finish (m,b.2) = true) :
    (CoherenceTree.split m l r).withAngles p s cuts finish b = true := Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

end LinePackings.RankThreeGram
