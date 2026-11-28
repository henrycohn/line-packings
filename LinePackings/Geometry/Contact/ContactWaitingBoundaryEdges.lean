module

public import LinePackings.Geometry.Contact.ContactTraceRegionExteriors
public import LinePackings.Census.CyclicEdgeKeys
public import LinePackings.Census.BoundaryEdgeWords
public import LinePackings.Census.DirectedBoundaryEdges
import Mathlib.Data.List.Nodup

/-! # Recorded edges occur on at most one waiting boundary

Two disjoint waiting regions would expose two distinct incident faces.
The already recorded side supplies a third region beside the same edge.
Actual edge incidence excludes this, preserving the literal raw keys.
-/

public section

namespace LinePackings

theorem contactDart_eq_or_symm_of_ordered_names_eq {N : ℕ} (P : LinePacking 3 N)
    (name : LiftedVertex N → ℕ) (C : Set (LiftedVertex N)) (hinj : Set.InjOn name C)
    (e f : ContactDart P) (he0 : e.fst ∈ C) (he1 : e.snd ∈ C)
    (hf0 : f.fst ∈ C) (hf1 : f.snd ∈ C)
    (hkey : Census.orderedPair (name e.fst) (name e.snd) = Census.orderedPair (name f.fst) (name f.snd)) :
    e = f ∨ e = f.symm := by
  rcases (Census.orderedPair_eq_iff _ _ _ _).mp hkey with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext (hinj he0 hf0 h0) (hinj he1 hf1 h1)))
  · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext (hinj he0 hf1 h0) (hinj he1 hf0 h1)))

theorem mem_named_dart_boundaryEdges_iff {N n : ℕ} (P : LinePacking 3 N)
    (d : Fin n → ContactDart P) (hHead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (name : LiftedVertex N → ℕ) (key : ℕ × ℕ) :
    key ∈ Census.boundaryEdges (List.ofFn (fun i => name (d i).fst)) ↔
      ∃ i, Census.orderedPair (name (d i).fst) (name (d i).snd) = key := by
  rw [Census.mem_boundaryEdges_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,by rw [hHead i]; exact hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,by rw [← hHead i]; exact hi⟩

theorem mem_named_directed_dart_edges_iff {N n : ℕ} (P : LinePacking 3 N)
    (d : Fin n → ContactDart P) (hHead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (name : LiftedVertex N → ℕ) (a b : ℕ) :
    (a,b) ∈ Census.directedBoundaryEdges (List.ofFn (fun i => name (d i).fst)) ↔
      ∃ i, name (d i).fst = a ∧ name (d i).snd = b := by
  rw [Census.directedBoundaryEdges_ofFn,List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨ha,hb⟩ := Prod.mk.inj hi
    exact ⟨i,ha,(congrArg name (hHead i)).trans hb⟩
  · rintro ⟨i,ha,hb⟩
    exact ⟨i,Prod.ext ha ((congrArg name (hHead i)).symm.trans hb)⟩

theorem sphereContactArc_eq_of_ordered_names_eq {N : ℕ} (P : LinePacking 3 N)
    (name : LiftedVertex N → ℕ) (C : Set (LiftedVertex N)) (hinj : Set.InjOn name C)
    (e f : ContactDart P) (he0 : e.fst ∈ C) (he1 : e.snd ∈ C)
    (hf0 : f.fst ∈ C) (hf1 : f.snd ∈ C)
    (hkey : Census.orderedPair (name e.fst) (name e.snd) = Census.orderedPair (name f.fst) (name f.snd)) :
    sphereContactArc P e = sphereContactArc P f := by
  rcases (Census.orderedPair_eq_iff _ _ _ _).mp hkey with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have heq : e = f := SimpleGraph.Dart.ext _ _ (Prod.ext (hinj he0 hf0 h0) (hinj he1 hf1 h1))
    exact congrArg (sphereContactArc P) heq
  · have heq : e = f.symm := SimpleGraph.Dart.ext _ _ (Prod.ext (hinj he0 hf1 h0) (hinj he1 hf0 h1))
    exact (congrArg (sphereContactArc P) heq).trans (sphereContactArc_symm P f)

theorem contact_edge_unique_waiting_boundary_of_recorded {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S R T : Set (UnitSphere (Space 3))) (hRegular : interior (closure S) = S)
    (hRopen : IsOpen R) (hTopen : IsOpen T)
    (hTraceS : frontier S ⊆ sphereContactTrace P) (hTraceR : frontier R ⊆ sphereContactTrace P)
    (hTraceT : frontier T ⊆ sphereContactTrace P) (hR : R ⊆ S) (hT : T ⊆ S)
    (hRT : Disjoint R T) (faces : List (ContactFaceBase P))
    (hDisjoint : ∀ x ∈ faces, Disjoint (contactFace P x) R ∧ Disjoint (contactFace P x) T)
    (e : ContactDart P)
    (hRecorded : sphereContactArc P e ⊆ frontier S ∨
      ∃ x ∈ faces, sphereContactArc P e ⊆ frontier (contactFace P x))
    (heR : sphereContactArc P e ⊆ frontier R) (heT : sphereContactArc P e ⊆ frontier T) : False := by
  rcases hRecorded with hOuter | ⟨x,hx,hFace⟩
  · have hROut : Disjoint R (closure S)ᶜ := Set.disjoint_left.mpr
      (fun _ hr hout => hout (subset_closure (hR hr)))
    have hTOut : Disjoint T (closure S)ᶜ := Set.disjoint_left.mpr
      (fun _ ht hout => hout (subset_closure (hT ht)))
    have hFront := frontier_compl_closure_eq_of_regular S hRegular
    have hTraceOut : frontier (closure S)ᶜ ⊆ sphereContactTrace P := hFront ▸ hTraceS
    have heOut : sphereContactArc P e ⊆ frontier (closure S)ᶜ := hFront.symm ▸ hOuter
    exact contact_edge_not_on_three_disjoint_open_frontiers P hc hstar R T (closure S)ᶜ
      hRopen hTopen isClosed_closure.isOpen_compl hTraceR hTraceT hTraceOut hRT hROut hTOut e heR heT heOut
  · exact contact_edge_not_on_three_disjoint_open_frontiers P hc hstar R T (contactFace P x)
      hRopen hTopen (isOpen_contactFace P x) hTraceR hTraceT (frontier_contactFace_subset_trace P x)
      hRT (hDisjoint x hx).1.symm (hDisjoint x hx).2.symm e heR heT hFace

theorem waiting_boundary_edge_keys_nodup {N : ℕ} {ι : Type*} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3))) (hRegular : interior (closure S) = S)
    (hTraceS : frontier S ⊆ sphereContactTrace P) (name : LiftedVertex N → ℕ)
    (hName : Set.InjOn name {v | liftedSpherePoint P v ∈ closure S})
    (waiting : List ι) (faces : List (ContactFaceBase P)) (region : ι → Set (UnitSphere (Space 3)))
    (hOpen : ∀ i ∈ waiting, IsOpen (region i))
    (hTrace : ∀ i ∈ waiting, frontier (region i) ⊆ sphereContactTrace P)
    (hSub : ∀ i ∈ waiting, region i ⊆ S)
    (hDisjoint : (waiting.map region).Pairwise Disjoint)
    (hProcessed : ∀ x ∈ faces, ∀ i ∈ waiting, Disjoint (contactFace P x) (region i))
    (n : ι → ℕ) (hn : ∀ i ∈ waiting, 3 ≤ n i) (d : ∀ i, Fin (n i) → ContactDart P)
    (hHead : ∀ i ∈ waiting, ∀ j, (d i j).snd = (d i (finRotate (n i) j)).fst)
    (hInj : ∀ i ∈ waiting, Function.Injective (fun j => (d i j).fst))
    (hArc : ∀ i ∈ waiting, ∀ j, sphereContactArc P (d i j) ⊆ frontier (region i))
    (hRecorded : ∀ i ∈ waiting, ∀ j, sphereContactArc P (d i j) ⊆ frontier S ∨
      ∃ x ∈ faces, sphereContactArc P (d i j) ⊆ frontier (contactFace P x)) :
    (waiting.flatMap (fun i => Census.boundaryEdges (List.ofFn (fun j => name (d i j).fst)))).Nodup := by
  have hArcS (i : ι) (hi : i ∈ waiting) (j : Fin (n i)) : sphereContactArc P (d i j) ⊆ closure S :=
    (hArc i hi j).trans (frontier_subset_closure.trans (closure_mono (hSub i hi)))
  have hFirst (i : ι) (hi : i ∈ waiting) (j : Fin (n i)) :
      liftedSpherePoint P (d i j).fst ∈ closure S := hArcS i hi j (fst_mem_sphereContactArc P (d i j))
  have hSecond (i : ι) (hi : i ∈ waiting) (j : Fin (n i)) :
      liftedSpherePoint P (d i j).snd ∈ closure S := hArcS i hi j (snd_mem_sphereContactArc P (d i j))
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    rw [Census.boundaryEdges_ofFn]
    apply Census.cyclic_edge_keys_nodup (hn i hi)
    intro j k h
    exact hInj i hi (hName (hFirst i hi j) (hFirst i hi k) h)
  · have hRegions := List.pairwise_map.mp hDisjoint
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hDis => ?_) hRegions
    apply List.disjoint_left.mpr
    intro key hki hkj
    obtain ⟨a,ha⟩ := (Census.mem_boundaryEdges_ofFn (fun a => name (d i a).fst) key).mp hki
    obtain ⟨b,hb⟩ := (Census.mem_boundaryEdges_ofFn (fun b => name (d j b).fst) key).mp hkj
    have hKey : Census.orderedPair (name (d i a).fst) (name (d i a).snd) =
        Census.orderedPair (name (d j b).fst) (name (d j b).snd) := by
      rw [hHead i hi a,hHead j hj b]
      exact ha.trans hb.symm
    have hEq := sphereContactArc_eq_of_ordered_names_eq P name _ hName (d i a) (d j b)
      (hFirst i hi a) (hSecond i hi a) (hFirst j hj b) (hSecond j hj b) hKey
    have hOther : sphereContactArc P (d i a) ⊆ frontier (region j) := hEq.symm ▸ hArc j hj b
    exact False.elim (contact_edge_unique_waiting_boundary_of_recorded P hc hstar S (region i) (region j)
      hRegular (hOpen i hi) (hOpen j hj) hTraceS (hTrace i hi) (hTrace j hj) (hSub i hi) (hSub j hj)
      hDis faces (fun x hx => ⟨hProcessed x hx i hi,hProcessed x hx j hj⟩) (d i a) (hRecorded i hi a)
      (hArc i hi a) hOther)

end LinePackings
