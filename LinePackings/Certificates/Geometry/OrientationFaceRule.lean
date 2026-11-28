module

public import LinePackings.Certificates.Geometry.FaceTriples
public import LinePackings.Certificates.Geometry.OrientationChoice
public import LinePackings.Certificates.Geometry.OrientationSigns
public import LinePackings.Certificates.Geometry.RotationFaceOrbitsTriples
public import LinePackings.Geometry.Peeling.BoundedCatalogueFaceDirections
public import LinePackings.Geometry.Peeling.SelectedRotationPacking
import LinePackings.Certificates.Map.Sound
import Mathlib.Data.List.FinRange

/-!
# The packed face orientation rule on a geometric terminal disk

The genuine face of the packing rules out a vanishing determinant for any
triple of its vertices. Its catalogue word supplies a supporting orientation
shared with the other faces. These two facts identify the sign for every
increasing triple beginning at any dart of the packed face.
-/

@[expose] public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map LinePackings.Census LinePackings.Census.PackedDisk

private theorem distinct_triple {n : ℕ} (x : Fin n → Space 3)
    (h : ∀ i j k : Fin n, i < j → j < k → tripleDet (x i) (x j) (x k) ≠ 0)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    tripleDet (x i) (x j) (x k) ≠ 0 := by
  have cases' : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨
      (j < i ∧ i < k) ∨ (i < k ∧ k < j) ∨ (k < j ∧ j < i) := by omega
  rcases cases' with a | a | a | a | a | a
  · exact h _ _ _ a.1 a.2
  · rw [tripleDet_cyclic]; exact h _ _ _ a.1 a.2
  · rw [← tripleDet_cyclic (x k)]; exact h _ _ _ a.1 a.2
  · rw [tripleDet_swap_left]; exact neg_ne_zero.mpr (h _ _ _ a.1 a.2)
  · rw [tripleDet_swap_right]; exact neg_ne_zero.mpr (h _ _ _ a.1 a.2)
  · rw [tripleDet_cyclic, tripleDet_swap_left]
    exact neg_ne_zero.mpr (h _ _ _ a.1 a.2)

private theorem spatial_face_nonzero {N : ℕ} {P : LinePacking 3 N} {label : LiftedVertex N → ℕ}
    {words : List ℕ} (F : PackedFaceBoundary P label words) (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    {i j k : Fin F.length} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    tripleDet (F.point i) (F.point j) (F.point k) ≠ 0 := by
  obtain ⟨rev,signed⟩ := F.exists_oriented_triples hc hs
  apply distinct_triple _ ?_ hij hjk hki
  intro a b c hab hbc hz
  have pos := signed a b c hab hbc
  rw [F.det_orientedPoint,hz] at pos
  cases rev <;> simp at pos

/-- The signed point indexed by a packed lifted vertex. -/
noncomputable def pointOfLabel {N : ℕ} (X : Configuration 3 N) (z : ℕ) : Space 3 :=
  signedMapPoint X (z/2) z

private theorem pointOfLabel_fin {N : ℕ} (X : Configuration 3 N) (z : Fin (2*N)) :
    pointOfLabel X z = liftedPoint X (decodeRotationVertex z) := by
  exact signedMapPoint_fin X (decodeRotationVertex z).1 z.val

private theorem pointOfLabel_reflect {N : ℕ} (rev : Bool) (X : Configuration 3 N) (z : Fin (2*N)) :
    pointOfLabel (if rev then -X else X) z =
      if rev then -liftedPoint X (decodeRotationVertex z) else liftedPoint X (decodeRotationVertex z) := by
  rw [pointOfLabel_fin]
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  simp only [liftedPoint,Pi.neg_apply]
  split <;> rfl

/-- Strictness of all the triples of a single labelled rotation word;
the direction comes from the same choice used at every other word. -/
theorem catalogue_word_triples {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (hc : 0 < coherence s.packing.val)
    {reverse : Bool} (sides : OrientedRotationSides (s.inRotation w) e reverse)
    {word : List (Fin (2*N))} (hw : word ∈ e.faces) :
    let Y := if reverse then -(s.inRotation w) else s.inRotation w
    ∀ i j k : Fin word.length, i < j → j < k →
      0 < tripleDet (pointOfLabel Y (word.get i)) (pointOfLabel Y (word.get j)) (pointOfLabel Y (word.get k)) := by
  let X := s.inRotation w
  let Y := if reverse then -X else X
  let v := s.leaf.rotationLift w ∘ decodeRotationVertex
  obtain ⟨base,n,d,hn,hn',hhead,hinj,hrange,harc,hrot⟩ := s.leaf.exists_rotation_ordered_face hm hw
  let label (u : LiftedVertex N) := 2*u.1.val+u.2.toNat
  let F : PackedFaceBoundary s.packing label (List.ofFn (fun i => label (d i).fst)) :=
    ⟨base,n,d,hn,hn',hhead,hinj,hrange,harc,List.IsRotated.refl _⟩
  have perm : (word.map v).Perm (List.ofFn (fun i => (d i).fst)) := by
    cases hr : w.reverse
    · simpa only [hr,Bool.false_eq_true,ite_false,v] using hrot.perm
    · exact (List.reverse_perm _).symm.trans (by simpa only [hr,ite_true,v] using hrot.perm)
  have card : word.length = n := by simpa only [List.length_map,List.length_ofFn] using perm.length_eq
  have noDup := perm.nodup_iff.mpr (List.nodup_ofFn.mpr (fun i j h => hinj (congrArg Prod.fst h)))
  have inj : Function.Injective (fun i : Fin word.length => v (word.get i)) :=
    List.nodup_ofFn.mp (by simpa only [List.get_eq_getElem,List.ofFn_getElem_eq_map] using noDup)
  have rep (i : Fin word.length) : ∃ a : Fin n, (d a).fst = v (word.get i) :=
    List.mem_ofFn.mp (perm.mem_iff.mp (List.mem_map_of_mem (word.get_mem i)))
  let p (i : Fin word.length) := liftedPoint X (decodeRotationVertex (word.get i))
  have pull (i : Fin word.length) : p i = liftedPoint s.packing.val (v (word.get i)) :=
    (s.leaf.liftedPoint_rotationLift w _).symm
  have nz (i j k : Fin word.length) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
      tripleDet (p i) (p j) (p k) ≠ 0 := by
    obtain ⟨a,ha⟩ := rep i
    obtain ⟨b,hb⟩ := rep j
    obtain ⟨c,hc'⟩ := rep k
    rw [pull,pull,pull,← ha,← hb,← hc']
    apply spatial_face_nonzero F hc s.stars
    · exact fun h => hij (inj (ha.symm.trans ((congrArg (fun m => (d m).fst) h).trans hb)))
    · exact fun h => hjk (inj (hb.symm.trans ((congrArg (fun m => (d m).fst) h).trans hc')))
    · exact fun h => hki (inj (hc'.symm.trans ((congrArg (fun m => (d m).fst) h).trans ha)))
  change ∀ i j k : Fin word.length, i < j → j < k →
    0 < tripleDet (pointOfLabel Y (word.get i)) (pointOfLabel Y (word.get j)) (pointOfLabel Y (word.get k))
  apply tripleDet_pos_of_strict_edges
  intro i j hji hjn
  let next := finRotate word.length i
  have hne := nz i next j (Ne.symm (finRotate_ne_self_of_two_le (by omega) i)) hjn.symm hji
  have hed := (mem_directedBoundaryEdges_iff word _ _).mpr ⟨i,rfl,rfl⟩
  have weak := sides word hw _ _ hed _ (word.get_mem j)
  change (if reverse then tripleDet (p i) (p next) (p j) ≤ 0 else 0 ≤ tripleDet (p i) (p next) (p j)) at weak
  simp only [Y,pointOfLabel_reflect]
  cases reverse
  · exact lt_of_le_of_ne weak hne.symm
  · simpa only [ite_true, tripleDet_neg, neg_pos] using lt_of_le_of_ne weak hne

private theorem nthN_fin (l : List ℕ) (i : Fin l.length) : nthN l i.val = l.get i := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

private theorem walk_ldart {t D : ℕ} {f : List ℕ} (h : WalkFrom t D f) : ∀ d ∈ f, LDart t d := by
  induction f generalizing D with
  | nil => simp
  | cons a f ih =>
    exact List.forall_mem_cons.mpr ⟨(fstep_iff.mp h.1).2.1,ih h.2⟩

private theorem pointOfLabel_tail {N t d : ℕ} (X : Configuration 3 N) (hd : LDart t d) :
    pointOfLabel X (tailLabel d) = signedMapPoint X (lv d) (ls d) := by
  have hlt := (ldart_iff.mp hd).1
  have hv : tailLabel d / 2 = lv d := by
    change (2*(d%288/24) + d/288)/2 = d%288/24
    omega
  have hsg : (tailLabel d) % 2 = ls d % 2 := by
    change (2*(d%288/24) + d/288)%2 = (d/288)%2
    omega
  simp only [pointOfLabel, hv, signedMapPoint, sgnR, hsg]

/-- The face-sign constructor of `Realizes` for the full unit configuration in
one ambient orientation. The face correspondence is checked on each orbit once. -/
theorem packed_face_sign {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (hc : 0 < coherence s.packing.val)
    {fs : List (List ℕ)} (orbits : FaceOrbits t fs)
    (words : fs.all (fun g => e.faces.any (fun w => decide ((g.map tailLabel).IsRotated (w.map Fin.val)))) = true)
    {reverse : Bool} (sides : OrientedRotationSides (s.inRotation w) e reverse)
    {f : List ℕ} {i j k : ℕ} (hf : WalkFrom t (lastN f) f) (simple : f.Nodup)
    (hij : i < j) (hjk : j < k) (hk : k < f.length) :
    let x := orientRows reverse (mapCoordinates (s.inRotation w))
    SignIs ((ls (nthN f i) + ls (nthN f j) + ls (nthN f k)) % 2)
      (det3 (x (lv (nthN f i))) (x (lv (nthN f j))) (x (lv (nthN f k)))) := by
  let Y := if reverse then -(s.inRotation w) else s.inRotation w
  obtain ⟨word,hw,hrot⟩ := orbits.exists_word e.faces Fin.val words (⟨by omega,hf,simple⟩ : Face t f)
  let R (a b c : ℕ) := 0 < tripleDet (pointOfLabel Y a) (pointOfLabel Y b) (pointOfLabel Y c)
  have cyc (a b c : ℕ) : R a b c → R b c a := by
    dsimp only [R]
    rw [tripleDet_cyclic]
    exact id
  have hword (a b c : Fin (word.map Fin.val).length) (hab : a < b) (hbc : b < c) :
      R ((word.map Fin.val).get a) ((word.map Fin.val).get b) ((word.map Fin.val).get c) := by
    let index (u : Fin (word.map Fin.val).length) : Fin word.length := ⟨u.val, by simpa using u.isLt⟩
    simpa only [R, Y, List.get_eq_getElem,List.getElem_map] using
      catalogue_word_triples s hm hc sides hw (index a) (index b) (index c) hab hbc
  let atPos (m : ℕ) (h : m < f.length) : Fin (f.map tailLabel).length := ⟨m, by simpa only [List.length_map] using h⟩
  have hi : i < f.length := by omega
  have hj : j < f.length := by omega
  have h := hrot.symm.ordered_triples cyc hword (atPos i hi) (atPos j hj) (atPos k hk) hij hjk
  have tail (v : ℕ) (hv : v < f.length) :
      pointOfLabel Y (tailLabel f[v]) = signedMapPoint Y (lv f[v]) (ls f[v]) :=
    pointOfLabel_tail Y (walk_ldart hf _ (List.getElem_mem hv))
  have nth (v : ℕ) (hv : v < f.length) : nthN f v = f[v] := nthN_fin f ⟨v,hv⟩
  simp only [R, List.get_eq_getElem,List.getElem_map, atPos] at h
  rw [tail i hi,tail j hj,tail k hk] at h
  dsimp only
  rw [← mapCoordinates_orientation, nth i hi, nth j hj, nth k hk]
  exact signIs_of_signed_triple_pos h

end LinePackings.Certificates
