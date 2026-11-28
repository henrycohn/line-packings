module

public import LinePackings.Certificates.Geometry.RotationCorners
public import LinePackings.Certificates.Geometry.RotationWord
public import LinePackings.Certificates.Geometry.RotationFaceOrbits
import LinePackings.Geometry.Topology.CyclicOrderTools
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange

/-! # Disk faces in the spherical cover of the packed table

The orientation bit of a leaf can be applied to every sheet at once.
With this choice, its certified successor at every corner is exactly the
face step in the table. Reversing the cycle and flipping every sheet gives
the other lift of the same projective face.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk
open LinePackings.Certificates.Map PackedDiskBridge

/-- The lifted dart from label `a` to label `b`, with labels encoded as twice
the projective vertex plus its sheet. -/
def liftBetween (a b : ℕ) : ℕ := 288*(a%2) + dartBetween a b

/-- The darts along the cyclic listing of vertices. -/
def faceDarts {n : ℕ} (v : Fin n → ℕ) : List ℕ :=
  List.ofFn (fun i => liftBetween (v i) (v (finRotate n i)))

def diskLabels (o LT : ℕ) (f : List ℕ) (i : Fin f.length) : ℕ := labelAt LT (f.get i) ^^^ o

def oppositeLabels {n : ℕ} (v : Fin n → ℕ) (i : Fin n) : ℕ := v i.rev ^^^ 1

-- Two labels have at most 24 possibilities each. These identities use the
-- literal dart format, including its fixed row width and sheet offset.
private theorem edge_fields : ∀ a b : Fin 24,
    dartBetween a b < 288 ∧ dartBetween a b / 24 = a.val/2 ∧
    rev (dartBetween a b) = dartBetween b a ∧
    b.val%2 = (a.val%2 + liftBetween a b)%2 ∧
    ∀ o : Fin 2, dartBetween (a.val ^^^ o.val) (b.val ^^^ o.val) = dartBetween a b := by
  decide +kernel

private theorem sheet_fields : ∀ (a : Fin 24) (o : Fin 2),
    a.val ^^^ o.val < 24 ∧ ((a.val ^^^ o.val) % 2 = 0 ↔ a.val % 2 = o.val) := by
  decide +kernel

theorem liftBetween_parts {a b : ℕ} (ha : a < 24) (hb : b < 24) :
    liftBetween a b < 576 ∧ liftBetween a b % 288 = dartBetween a b ∧
    liftBetween a b / 288 = a%2 ∧ tailLabel (liftBetween a b) = a := by
  obtain ⟨hlt,htail,_,_,_⟩ := edge_fields ⟨a,ha⟩ ⟨b,hb⟩
  change dartBetween a b < 288 at hlt
  change dartBetween a b / 24 = a/2 at htail
  have hlow : liftBetween a b % 288 = dartBetween a b := by unfold liftBetween; omega
  have hhigh : liftBetween a b / 288 = a%2 := by unfold liftBetween; omega
  refine ⟨by unfold liftBetween; omega, hlow, hhigh, ?_⟩
  unfold tailLabel
  rw [hlow, hhigh, htail]
  omega

theorem faceDarts_tailLabels {n : ℕ} {v : Fin n → ℕ} (hv : ∀ i, v i < 24) :
    (faceDarts v).map tailLabel = List.ofFn v := by
  rw [faceDarts, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => (liftBetween_parts (hv i) (hv _)).2.2.2)

/-- On the positive sheet the rotation at the central vertex sends the
outgoing neighbor to the incoming neighbor; on the negative sheet it sends
the incoming neighbor to the outgoing neighbor. -/
private def Turn (t a b c : ℕ) : Prop :=
  if b%2 = 0 then Dart t (dartBetween b c) ∧ nxt t (dartBetween b c) = dartBetween b a
  else Dart t (dartBetween b a) ∧ nxt t (dartBetween b a) = dartBetween b c

private theorem turn_of_fields {t o a b c : ℕ} (ho : o < 2)
    (ha : a < 24) (hb : b < 24) (hc : c < 24)
    (hd : Dart t (cE o a b c))
    (hs : nxt t (cE o a b c) = 24*(cE o a b c/24) + cB o a b c) :
    Turn t (a ^^^ o) (b ^^^ o) (c ^^^ o) := by
  have hba := edge_fields ⟨b,hb⟩ ⟨a,ha⟩
  have hbc := edge_fields ⟨b,hb⟩ ⟨c,hc⟩
  have hiff := (sheet_fields ⟨b,hb⟩ ⟨o,ho⟩).2
  change ((b ^^^ o) % 2 = 0 ↔ b%2 = o) at hiff
  rw [cE_eq_dartBetween (by omega)] at hd
  rw [cE_eq_dartBetween (by omega), cB_eq_neighbor (by omega)] at hs
  unfold Turn
  rw [hba.2.2.2.2 ⟨o,ho⟩, hbc.2.2.2.2 ⟨o,ho⟩]
  by_cases h : b%2 = o
  · simp only [hiff.mpr h, ite_true] at ⊢
    simp only [h, ite_true, hbc.2.1] at hd hs
    exact ⟨hd, by simpa only [dartBetween,h] using hs⟩
  · rw [ite_eq_right (mt hiff.mp h)]
    simp only [h, ite_false, hba.2.1] at hd hs
    exact ⟨hd, hs⟩

private theorem Turn.opposite {t a b c : ℕ} (h : Turn t a b c)
    (ha : a < 24) (hb : b < 24) (hc : c < 24) : Turn t (c ^^^ 1) (b ^^^ 1) (a ^^^ 1) := by
  unfold Turn at *
  rw [(edge_fields ⟨b,hb⟩ ⟨a,ha⟩).2.2.2.2 ⟨1,by decide⟩,
    (edge_fields ⟨b,hb⟩ ⟨c,hc⟩).2.2.2.2 ⟨1,by decide⟩]
  have hiff := (sheet_fields ⟨b,hb⟩ ⟨1,by decide⟩).2
  change ((b ^^^ 1) % 2 = 0 ↔ b%2 = 1) at hiff
  rcases Nat.mod_two_eq_zero_or_one b with he | he
  · rw [ite_eq_left he] at h
    rwa [ite_eq_right (fun h' => by have := hiff.mp h'; omega)]
  · rw [ite_eq_right (by omega)] at h
    rwa [ite_eq_left (hiff.mpr he)]

private theorem face_of_cyclic_steps {t n : ℕ} {D : Fin n → ℕ} (hn : 3 ≤ n)
    (hinj : Function.Injective D) (hstep : ∀ i, FStep t (D i) (D (finRotate n i))) :
    Face t (List.ofFn D) := by
  refine ⟨by simpa only [List.length_ofFn] using hn, (closed_iff_chain _ _).mpr ?_,
    List.nodup_ofFn.mpr hinj⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hne : List.ofFn D ≠ [] := fun e => Nat.succ_ne_zero _ (List.ofFn_eq_nil_iff.mp e)
  rw [Cycle.chain_ne_nil _ hne]
  apply List.IsChain.cons_of_ne_nil hne
  · apply List.isChain_ofFn.mpr
    intro i hi
    exact (finRotate_of_lt (Nat.lt_of_succ_lt_succ hi)) ▸ hstep ⟨i,by omega⟩
  · rw [List.getLast_ofFn_succ, List.head_ofFn]
    rw [show (⟨0, Nat.zero_lt_succ k⟩ : Fin (k+1)) = 0 from Fin.ext (by simp)]
    simpa only [finRotate_last] using hstep (Fin.last k)

private theorem faceDarts_of_turns {t n : ℕ} (v : Fin n → ℕ) (hn : 3 ≤ n)
    (hv : ∀ i, v i < 24) (hinj : Function.Injective v)
    (hclosed : ∀ d, Dart t d → Dart t (nxt t d))
    (hturn : ∀ i, Turn t (v ((finRotate n).symm i)) (v i) (v (finRotate n i))) :
    Face t (faceDarts v) := by
  let σ := finRotate n
  let D (i : Fin n) := liftBetween (v i) (v (σ i))
  have parts i := liftBetween_parts (hv i) (hv (σ i))
  have valid (i : Fin n) : LDart t (D i) := by
    apply ldart_iff.mpr
    refine ⟨(parts i).1, ?_⟩
    change Dart t (liftBetween (v i) (v (σ i)) % 288)
    rw [(parts i).2.1]
    have ht := hturn i
    unfold Turn at ht
    split at ht
    · exact ht.1
    · exact ht.2 ▸ hclosed _ ht.1
  apply face_of_cyclic_steps (D := D) hn
  · intro i j e
    apply hinj
    exact (parts i).2.2.2.symm.trans ((congrArg tailLabel e).trans (parts j).2.2.2)
  · intro i
    apply fstep_iff.mpr
    refine ⟨valid i, valid (σ i), ?_, ?_⟩
    · change liftBetween _ _ / 288 = (liftBetween _ _ / 288 + liftBetween _ _) % 2
      rw [(parts i).2.2.1,(parts (σ i)).2.2.1]
      exact (edge_fields ⟨_,hv i⟩ ⟨_,hv (σ i)⟩).2.2.2.1
    · change (if liftBetween _ _ / 288 = 0 then
          nxt t (liftBetween _ _ % 288) = rev (liftBetween _ _ % 288)
        else liftBetween _ _ % 288 = nxt t (rev (liftBetween _ _ % 288)))
      rw [(parts i).2.1,(parts (σ i)).2.1,(parts (σ i)).2.2.1,
        (edge_fields ⟨_,hv i⟩ ⟨_,hv (σ i)⟩).2.2.1]
      have ht := hturn (σ i)
      change Turn t (v (σ.symm (σ i))) (v (σ i)) (v (σ (σ i))) at ht
      rw [Equiv.symm_apply_apply] at ht
      unfold Turn at ht
      split at ht <;> rename_i hs
      · simp only [hs, ite_true]; exact ht.2
      · simp only [hs, ite_false]; exact ht.2.symm

private theorem xor_cancel {a b o : ℕ} (h : a ^^^ o = b ^^^ o) : a = b := by
  simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using congrArg (· ^^^ o) h

/-- The two lifted face words for a disk face, using the same orientation
and labelling as the accepted mask and successor checks. -/
theorem diskFaces_of_rotation {t o LT : ℕ} {faces : List ℕ} (ho : o ≤ 1)
    (hmask : ∀ j, Dart t j ↔ j ∈ (allSeq faces).map (cornerE o LT))
    (hsucc : ∀ c ∈ allSeq faces,
      nxt t (cornerE o LT c) = 24*(cornerE o LT c / 24) + cornerB o LT c)
    (hclosed : ∀ d, Dart t d → Dart t (nxt t d))
    (f : List ℕ) (hf : packFace f ∈ faces) (hn : 3 ≤ f.length) (hlen : f.length < 32)
    (hfsmall : ∀ v ∈ f, v < 32) (hsmall : ∀ i : Fin f.length, labelAt LT (f.get i) < 24)
    (hinj : Function.Injective (fun i : Fin f.length => labelAt LT (f.get i))) :
    Face t (faceDarts (diskLabels o LT f)) ∧ Face t (faceDarts (oppositeLabels (diskLabels o LT f))) := by
  let L := diskLabels o LT f
  let σ := finRotate f.length
  have hval (i) : L i < 24 := (sheet_fields ⟨_,hsmall i⟩ ⟨o,by omega⟩).1
  have hLi : Function.Injective L := by
    intro i j he
    exact hinj (xor_cancel (o := o) he)
  have turn (i) : Turn t (L (σ.symm i)) (L i) (L (σ i)) := by
    have hm : (packFace f, i.val) ∈ allSeq faces :=
      (mem_allSeq _ _).mpr ⟨hf, by change i.val < (packFace f &&& 31); rw [packFace_length _ hlen]; exact i.isLt⟩
    obtain ⟨he,hb⟩ := packFace_corner_codes o LT f hlen hfsmall i
    have hd := (hmask _).mpr (List.mem_map_of_mem hm)
    have hs := hsucc _ hm
    rw [he] at hd hs
    rw [hb] at hs
    exact turn_of_fields (by omega : o < 2) (hsmall _) (hsmall _) (hsmall _) hd hs
  refine ⟨faceDarts_of_turns L hn hval hLi hclosed turn,
    faceDarts_of_turns (oppositeLabels L) hn (fun i => (sheet_fields ⟨_,hval i.rev⟩ ⟨1,by decide⟩).1)
      (fun i j he => Fin.rev_injective (hLi (xor_cancel (o := 1) he))) hclosed ?_⟩
  intro i
  have before : (σ.symm i).rev = σ i.rev := by
    have h := finRotate_rev_finRotate (σ.symm i)
    change σ (σ (σ.symm i)).rev = (σ.symm i).rev at h
    rwa [Equiv.apply_symm_apply, eq_comm] at h
  have after : (σ i).rev = σ.symm i.rev :=
    (σ.eq_symm_apply).mpr (finRotate_rev_finRotate i)
  change Turn t (L (σ.symm i).rev ^^^ 1) (L i.rev ^^^ 1) (L (σ i).rev ^^^ 1)
  rw [before,after]
  exact (turn i.rev).opposite (hval _) (hval _) (hval _)

end LinePackings.Census.PackedDisk
