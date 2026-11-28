module

public import LinePackings.Geometry.BoundedPeelingLeaves
public import LinePackings.Census.CatalogueRotation
public import LinePackings.Geometry.Contact.ContactFaceBoundaryAntipode
import LinePackings.Geometry.Contact.ContactArcAntipodes
import LinePackings.Geometry.Topology.CyclicOrderTools
import Mathlib.Data.List.OfFn

/-! # Ordered faces of a matched signed rotation of any core order -/

@[expose] public section

namespace LinePackings

def Census.decodeRotationVertex {N : ℕ} (v : Fin (2*N)) : LiftedVertex N :=
  (⟨v.val / 2, by have := v.isLt; omega⟩, decide (v.val % 2 = 1))

/-- Pull a labelled lift all the way back to the packing used in the peeling. -/
def BoundedPeelingLeaf.rotationLift {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (w : Census.RotationWitness N)
    (v : LiftedVertex N) : LiftedVertex N :=
  let i := leaf.permutation.symm (w.permutation v.1)
  (i, (v.2.xor (w.switches v.1)).xor (leaf.switches i))

private theorem BoundedPeelingLeaf.rotationLift_toRaw {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (w : Census.RotationWitness N) (v : LiftedVertex N) :
    (leaf.permutation (leaf.rotationLift w v).1,
        (leaf.rotationLift w v).2.xor (leaf.switches (leaf.rotationLift w v).1)) =
      (w.permutation v.1,v.2.xor (w.switches v.1)) := by
  simp only [BoundedPeelingLeaf.rotationLift,Equiv.apply_symm_apply,Bool.xor_assoc,
    Bool.xor_self,Bool.xor_false]

theorem BoundedPeelingLeaf.rotationLift_injective {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (w : Census.RotationWitness N) :
    Function.Injective (leaf.rotationLift w) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hij : i = j := w.permutation.injective (leaf.permutation.symm.injective (congrArg Prod.fst h))
  subst j
  have hb := congrArg Prod.snd h
  change (a.xor (w.switches i)).xor (leaf.switches (leaf.permutation.symm (w.permutation i))) =
    (b.xor (w.switches i)).xor (leaf.switches (leaf.permutation.symm (w.permutation i))) at hb
  cases a <;> cases b <;> cases w.switches i <;>
    cases leaf.switches (leaf.permutation.symm (w.permutation i)) <;> simp_all

theorem BoundedPeelingLeaf.rotationLift_antipode {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (w : Census.RotationWitness N) (v : LiftedVertex N) :
    leaf.rotationLift w (liftedAntipode v) = liftedAntipode (leaf.rotationLift w v) := by
  rcases v with ⟨i, a⟩
  cases a <;> cases w.switches i <;> cases leaf.switches (leaf.permutation.symm (w.permutation i)) <;>
    simp_all [BoundedPeelingLeaf.rotationLift, liftedAntipode]

theorem BoundedPeelingLeaf.liftedPoint_rotationLift {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (w : Census.RotationWitness N) (v : LiftedVertex N) :
    liftedPoint P.val (leaf.rotationLift w v) =
      liftedPoint (fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)) v := by
  let Y : Configuration 3 N := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
  rw [← leaf.lifted_point_eq (leaf.rotationLift w v),leaf.rotationLift_toRaw]
  rcases v with ⟨i, a⟩
  change liftedPoint leaf.indexed.val (w.permutation i,a.xor (w.switches i)) = liftedPoint Y (i,a)
  cases a <;> cases hw : w.switches i <;> simp [Y,liftedPoint,hw,signValue]

theorem BoundedPeelingLeaf.rotationLift_adj_iff {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 0 < coherence P.val)
    {w : Census.RotationWitness N} {entry : Census.CatalogueRotation N}
    (hmatch : w.Matches entry cycle leaf.state) (u v : LiftedVertex N) :
    (liftedContactGraph P.val).Adj (leaf.rotationLift w u) (leaf.rotationLift w v) ↔
      entry.pattern u.1 v.1 = some (u.2.xor v.2) := by
  rw [← leaf.lifted_adj_iff,leaf.rotationLift_toRaw,leaf.rotationLift_toRaw,
    liftedContactGraph_adj_iff_contactMatrix _ leaf.indexed.property.1 (leaf.congruent.coherence_eq ▸ hc),
    ← leaf.edge_sign,hmatch.2.2.1]
  cases h : entry.pattern u.1 v.1 with
  | none => simp
  | some b =>
    simp only [Option.map_some,Option.some.injEq]
    cases b <;> cases u.2 <;> cases v.2 <;>
      cases w.switches u.1 <;> cases w.switches v.1 <;> decide +kernel

private def liftCode (v : ℕ × Bool) : ℕ := 2 * v.1 + v.2.toNat

private theorem liftCode_injective : Function.Injective liftCode := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  dsimp only [liftCode] at h
  have hij : i = j := by
    cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at h <;> omega
  subst j
  cases a <;> cases b <;> simp_all

private theorem reverse_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f (Fin.rev i)) := by
  apply List.ext_getElem
  · simp only [List.length_reverse,List.length_ofFn]
  · intro i hi _
    rw [List.getElem_reverse hi,List.getElem_ofFn,List.getElem_ofFn]
    apply congrArg f
    apply Fin.ext
    dsimp only [Fin.rev,Fin.val_mk]
    rw [List.length_ofFn]
    omega

private theorem exists_reversed_antipodal_face_word {N n : ℕ} {P : LinePacking 3 N}
    (x : ContactFaceBase P) (d : Fin n → ContactDart P)
    (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hinj : Function.Injective (fun i => (d i).fst.1))
    (hrange : Set.range (fun i => (d i).fst) = contactFaceVertices P x)
    (hArc : ∀ i, sphereContactArc P (d i) ⊆ frontier (contactFace P x)) :
    ∃ a : Fin n → ContactDart P,
      (∀ i, (a i).snd = (a (finRotate n i)).fst) ∧
      Function.Injective (fun i => (a i).fst.1) ∧
      Set.range (fun i => (a i).fst) = contactFaceVertices P (contactFaceBaseAntipode P x) ∧
      (∀ i, sphereContactArc P (a i) ⊆ frontier (contactFace P (contactFaceBaseAntipode P x))) ∧
      (∀ i, (a i).fst = liftedAntipode (d (Fin.rev i)).fst) := by
  let a (i : Fin n) := contactDartAntipode P (d (Fin.rev (finRotate n i))).symm
  have hfst (i : Fin n) : (a i).fst = liftedAntipode (d (Fin.rev i)).fst := by
    change liftedAntipode (d (Fin.rev (finRotate n i))).snd = _
    rw [hhead,finRotate_rev_finRotate]
  refine ⟨a,?_,?_,?_,?_,hfst⟩
  · intro i
    exact (hfst (finRotate n i)).symm
  · intro i j h
    change (a i).fst.1 = (a j).fst.1 at h
    rw [hfst i,hfst j] at h
    exact Fin.rev_injective (hinj h)
  · ext u
    change (∃ i, (a i).fst = u) ↔ u ∈ contactFaceVertices P (contactFaceBaseAntipode P x)
    simp_rw [hfst]
    constructor
    · rintro ⟨i,hi⟩
      rw [← hi,liftedAntipode_mem_contactFaceVertices_iff,← hrange]
      exact ⟨Fin.rev i,rfl⟩
    · intro hu
      have hu' := (liftedAntipode_mem_contactFaceVertices_iff P x (liftedAntipode u)).mp
        (by rwa [liftedAntipode_involutive])
      rw [← hrange] at hu'
      obtain ⟨i,hi⟩ := hu'
      exact ⟨Fin.rev i,by rw [Fin.rev_rev,show (d i).fst = _ from hi,liftedAntipode_involutive]⟩
  · intro i
    rw [← antipode_image_frontier_contactFace,show a i = _ from rfl,
      ← antipode_image_sphereContactArc,sphereContactArc_symm]
    exact Set.image_mono (hArc _)

/-- Each full catalogue word, after the checked common reversal and signed
relabelling, is an actual ordered face of the original packing. -/
theorem BoundedPeelingLeaf.exists_rotation_ordered_face {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) {w : Census.RotationWitness N} {entry : Census.CatalogueRotation N}
    (hmatch : w.Matches entry cycle leaf.state) {word : List (Fin (2*N))} (hword : word ∈ entry.faces) :
    let pulled := word.map (leaf.rotationLift w ∘ Census.decodeRotationVertex)
    ∃ x : ContactFaceBase P, ∃ n : ℕ, ∃ d : Fin n → ContactDart P,
      3 ≤ n ∧ n ≤ N ∧
      (∀ i, (d i).snd = (d (finRotate n i)).fst) ∧
      Function.Injective (fun i => (d i).fst.1) ∧
      Set.range (fun i => (d i).fst) = contactFaceVertices P x ∧
      (∀ i, sphereContactArc P (d i) ⊆ frontier (contactFace P x)) ∧
      List.IsRotated (if w.reverse then pulled.reverse else pulled) (List.ofFn (fun i => (d i).fst)) := by
  let names (u : LiftedVertex N) : ℕ × Bool :=
    (leaf.permutation u.1,u.2.xor (leaf.switches u.1))
  let code := liftCode ∘ names
  have hnames : Function.Injective names := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hij : i = j := leaf.permutation.injective (Fin.ext (congrArg Prod.fst h))
    subst j
    have hb := congrArg Prod.snd h
    change a.xor (leaf.switches i) = b.xor (leaf.switches i) at hb
    cases a <;> cases b <;> cases leaf.switches i <;> simp_all
  have hcode : Function.Injective code := liftCode_injective.comp hnames
  let pulled := word.map (leaf.rotationLift w ∘ Census.decodeRotationVertex)
  let oriented := if w.reverse then pulled.reverse else pulled
  have hmapped : oriented.map code ∈ w.mappedFaces entry := by
    unfold Census.RotationWitness.mappedFaces
    apply List.mem_map.mpr
    refine ⟨word,hword,?_⟩
    have heq : pulled.map code = word.map (fun v =>
        2 * (w.permutation (Census.decodeRotationVertex v).1).val +
          ((Census.decodeRotationVertex v).2.xor (w.switches (Census.decodeRotationVertex v).1)).toNat) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro v _
      simp only [code,names,liftCode,Function.comp_apply,BoundedPeelingLeaf.rotationLift,
        Equiv.apply_symm_apply,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    cases h : w.reverse <;> simp only [oriented,h,Bool.false_eq_true,ite_false,ite_true,
      List.map_reverse,heq,Census.decodeRotationVertex]
  obtain ⟨raw,hraw,⟨k,hk⟩⟩ := hmatch.exists_raw_face hmapped
  obtain ⟨lifted,hlifted,rfl⟩ := List.mem_map.mp hraw
  obtain ⟨base,hbase,hglued⟩ := (Census.mem_gluedFaceWords_iff ..).mp hlifted
  obtain ⟨x,n,d,hn,hn',_,hhead,hinj,hrange,hArc,hlist⟩ := leaf.ordered_face base hbase
  have hlist' : base.map (fun j => (Census.quotient cycle j,Census.sheet cycle j)) =
      (List.ofFn (fun i => (d i).fst)).map names := by
    simpa only [names,List.map_ofFn,Function.comp_def,Census.encodeLiftedVertex] using hlist
  have hrot {f : Fin n → ContactDart P}
      (heq : lifted.map liftCode = (List.ofFn (fun i => (f i).fst)).map code) :
      List.IsRotated oriented (List.ofFn (fun i => (f i).fst)) := by
    refine ⟨k,List.map_injective_iff.mpr hcode ?_⟩
    rw [List.map_rotate]
    exact hk.trans heq
  rcases hglued with h | h
  · refine ⟨x,n,d,hn,hn',hhead,hinj,hrange,hArc,hrot ?_⟩
    rw [h,hlist',List.map_map]
  · obtain ⟨a,ha,hai,har,haa,haf⟩ := exists_reversed_antipodal_face_word x d hhead hinj hrange hArc
    refine ⟨contactFaceBaseAntipode P x,n,a,hn,hn',ha,hai,har,haa,hrot ?_⟩
    have hanti (v : LiftedVertex N) : ((names v).1,!(names v).2) = names (liftedAntipode v) := by
      rcases v with ⟨i,b⟩
      cases b <;> cases leaf.switches i <;> simp_all [names,liftedAntipode]
    rw [h,hlist',← List.map_reverse,reverse_ofFn_eq]
    simp only [List.map_ofFn,haf,code]
    apply congrArg List.ofFn
    funext i
    exact congrArg liftCode (hanti _)

/-- The length of a matched table word is the number of vertices of a face of the packing. -/
theorem BoundedPeelingLeaf.exists_rotation_face_length {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) {w : Census.RotationWitness N} {e : Census.CatalogueRotation N}
    (hm : w.Matches e cycle leaf.state) {word : List (Fin (2*N))} (hw : word ∈ e.faces) :
    ∃ x : ContactFaceBase P, word.length = (contactFaceVertices P x).ncard := by
  obtain ⟨x, n, d, _, _, _, hproj, hrange, _, hrot⟩ := leaf.exists_rotation_ordered_face hm hw
  have hinj : Function.Injective (fun i => (d i).fst) := fun _ _ h => hproj (congrArg Prod.fst h)
  refine ⟨x, ?_⟩
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
  have h := hrot.perm.length_eq
  cases hrev : w.reverse <;> simpa only [hrev, Bool.false_eq_true, ite_false, ite_true,
    List.length_reverse, List.length_map, List.length_ofFn] using h

theorem BoundedPeelingLeaf.exists_rotation_face_vertices {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) {w : Census.RotationWitness N} {entry : Census.CatalogueRotation N}
    (hmatch : w.Matches entry cycle leaf.state) {word : List (Fin (2*N))} (hword : word ∈ entry.faces) :
    ∃ x : ContactFaceBase P, ∀ v ∈ word,
      leaf.rotationLift w (Census.decodeRotationVertex v) ∈ contactFaceVertices P x := by
  obtain ⟨x,n,d,_,_,_,_,hrange,_,hrot⟩ := leaf.exists_rotation_ordered_face hmatch hword
  refine ⟨x,fun v hv => ?_⟩
  have hm : leaf.rotationLift w (Census.decodeRotationVertex v) ∈
      word.map (leaf.rotationLift w ∘ Census.decodeRotationVertex) := List.mem_map.mpr ⟨v,hv,rfl⟩
  have hm' := hrot.mem_iff.mp (by cases w.reverse <;> simpa using hm)
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm'
  exact hrange ▸ Set.mem_range.mpr ⟨i,hi⟩

end LinePackings
