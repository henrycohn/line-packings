module

public import LinePackings.Certificates.Geometry.RotationPacking
public import LinePackings.Certificates.Geometry.RotationCorners
public import LinePackings.Census.PackedDiskBridge.Replay
import LinePackings.Geometry.Gram.GramStatistics
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The packed disk has exactly as many darts as the packing has contacts

Every disk corner occupies one distinct dart in the mask. Counting its
center instead gives the geometric degree at each line. This equality lets
the geometric realization of the packed darts also recover every contact.
-/

public section
namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge

private theorem sum_label_counts {N : ℕ} (xs : List ℕ) (hx : ∀ v ∈ xs, v < N) :
    ∑ i : Fin N, xs.count i.val = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha : a < N := hx a List.mem_cons_self
    have eqn (i : Fin N) : (a::xs).count i.val =
        xs.count i.val + if i = (⟨a,ha⟩ : Fin N) then 1 else 0 := by
      by_cases hi : i.val = a
      · simp [hi,Fin.ext_iff]
      · simp [List.count_cons_of_ne (Ne.symm hi), Fin.ext_iff, hi]
    simp only [eqn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)), List.length_cons]

private theorem cornerCount_packed (fs : List (List ℕ)) (K : ℕ)
    (hf : ∀ f ∈ fs, f.length < 32) :
    (allSeq (fs.reverse.map packFace)).length =
      (fs.flatMap (List.map (quotient K))).length := by
  have seq_len (f n : ℕ) : (faceSeqN f n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  have forward (gs : List (List ℕ)) (hg : ∀ g ∈ gs, g.length < 32) :
      (allSeq (gs.map packFace)).length = (gs.map List.length).sum := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      change (faceSeqN (packFace g) (packFace g &&& 31) ++ allSeq (gs.map packFace)).length = _
      rw [List.length_append, seq_len, packFace_length _ (hg _ List.mem_cons_self),
        ih (fun f h => hg _ (List.mem_cons_of_mem _ h))]
      rfl
  rw [forward _ (fun g hg => hf _ (List.mem_reverse.mp hg)), List.map_reverse,List.sum_reverse]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simpa only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_map]
      using congrArg (f.length + ·) (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

private theorem sum_corner_lengths {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) :
    (s.leaf.state.faces.map List.length).sum = ∑ i, (contactNeighbors s.leaf.indexed.val i).card := by
  let fs := s.leaf.state.faces
  let K := s.walk.length
  have hq : ∀ v ∈ fs.flatMap (List.map (quotient K)), v < N := by
    intro v hv
    obtain ⟨f,hf,hh⟩ := List.mem_flatMap.mp hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    have h := s.leaf.disk_label_lt hf hx
    have hn' := s.leaf.next_vertex_le
    have hK := s.length_le_order
    dsimp only [K]
    unfold quotient
    split <;> omega
  calc
    _ = (fs.flatMap (List.map (quotient K))).length := by
      simp only [List.length_flatMap,List.length_map,fs]
    _ = ∑ i : Fin N, corners K s.leaf.state i.val := (sum_label_counts _ hq).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => (s.leaf.degree_corners i).2)

/-- Cardinality of the projected dart mask as an independent invariant of
the packing. The order includes isolated lines. -/
theorem SelectedPeeling.card_packedDarts {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hn : N ≤ 12) {tab : List ℕ} {l : PS} {idx : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l idx) :
    ((List.range 288).filter (LinePackings.Certificates.Map.dartB (entry tab idx))).length =
      ∑ i, (contactNeighbors s.leaf.indexed.val i).card := by
  obtain ⟨o,LT,_,_,_,_,hdarts,hu,_⟩ := hm.exists_rotation
  let xs := (allSeq l.faces).map (cornerE o LT)
  let ys := (List.range 288).filter (LinePackings.Certificates.Map.dartB (entry tab idx))
  have hmasks : xs.Perm ys := by
    apply (List.perm_ext_iff_of_nodup hu (List.nodup_range.filter _)).mpr
    intro d
    rw [← hdarts,List.mem_filter,List.mem_range]
    exact ⟨fun hd => ⟨(LinePackings.Certificates.Map.dart_iff.mp hd).1,hd⟩,fun h => h.2⟩
  have hlen (f) (hf : f ∈ s.leaf.state.faces) : f.length < 32 := by
    have := s.leaf.disk_face_length_le hf; omega
  calc
    _ = xs.length := hmasks.length_eq.symm
    _ = (allSeq l.faces).length := List.length_map _
    _ = (s.leaf.state.faces.flatMap (List.map (quotient s.walk.length))).length := by
      rw [he.encoded,cornerCount_packed _ _ hlen]
    _ = (s.leaf.state.faces.map List.length).sum := by
      simp only [List.length_flatMap,List.length_map]
    _ = _ := sum_corner_lengths s

theorem SelectedPeeling.card_packedDarts_eq_face_sum {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hn : N ≤ 12) {tab : List ℕ} {l : PS} {idx : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l idx) :
    ((List.range 288).filter (LinePackings.Certificates.Map.dartB (entry tab idx))).length =
      (s.leaf.state.faces.map List.length).sum :=
  (s.card_packedDarts hn he hm).trans (sum_corner_lengths s).symm

private theorem degree_total {N d : ℕ} {X : Configuration d N} (hX : IsLinePacking X) :
    ∑ i, (contactNeighbors X i).card =
      ∑ i, ∑ j, (if |inner ℝ (X i) (X j)| = coherence X then 1 else 0 : ℕ) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_eq_sum_ones,contactNeighbors,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp [hX.1 i,hX.coherence_lt_one.ne']
  · simp [hj]

theorem Congruent.sum_contact_degrees {N d : ℕ} {X Y : Configuration d N}
    (h : Congruent X Y) (hX : IsLinePacking X) (hY : IsLinePacking Y) :
    ∑ i, (contactNeighbors X i).card = ∑ i, (contactNeighbors Y i).card := by
  classical
  rw [degree_total hX,degree_total hY, ← h.coherence_eq]
  exact h.sum_abs_inner (fun a => if a = coherence X then (1:ℕ) else 0)

end LinePackings
