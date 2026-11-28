module

public import LinePackings.Geometry.Contact.ContactDiskExpansions
public import LinePackings.Geometry.FiniteDescentPaths
import LinePackings.Geometry.FiniteQueueDictionaries
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Nodup

/-! # The actual processed-face and ordered waiting-disk history

All private states consist of constructed geometric objects. Each first
waiting disk is replaced by its complete actual source-ordered gaps; the
remaining objects are retained. No state or history certificate is a
public source input.
-/

public section

namespace LinePackings

open scoped OnePoint

private structure WaitingDisk {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) where
  n : ℕ
  hn : 3 ≤ n
  d : Fin n → ContactDart P
  hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst
  hinj : Function.Injective (fun i => (d i).fst)
  Φ : AddCircle (n : ℝ) → UnitSphere (Space 3)
  hΦ : Topology.IsClosedEmbedding Φ
  hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t
  c : AddCircle (n : ℝ) → ℂ
  hc : Topology.IsClosedEmbedding c
  hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
    segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0))
  hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ)
  U : Set ℂ
  hoU : IsOpen U
  hUconn : IsConnected U
  hUcompact : IsCompact (closure U)
  hUfront : frontier U = Set.range c
  hUint : interior (closure U) = U
  hUchar : ∀ y, y ∉ Set.range c →
    (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ y) ↔ y ∈ U)
  hUoff : U ⊆ (Set.range c)ᶜ
  hUbounded : Bornology.IsBounded U
  hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U
  S : Set (UnitSphere (Space 3))
  hSdef : S = T ⁻¹' ((↑) '' U)
  hoS : IsOpen S
  hS : IsConnected S
  hfS : frontier S = Set.range Φ
  B : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U
  hBopen : B '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U}
  hBsphere : B '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c}
  hBclock : ∀ y, (B (standardDiskBoundaryPoint (n : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = c y
  H : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S
  hHvalue : ∀ z, (H z).val = T.symm ((B z).val : OnePoint ℂ)
  hHopen : H '' {z | ‖z.val‖ < 1} = {z : closure S | z.val ∈ S}
  hHsphere : H '' {z | ‖z.val‖ = 1} = {z : closure S | z.val ∈ Set.range Φ}
  hHclock : ∀ y, (H (standardDiskBoundaryPoint (n : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = Φ y
  hpole : T.symm ∞ ∉ closure S


private theorem WaitingDisk.pos {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} (D : WaitingDisk P T) : 0 < D.n := by
  have := D.hn
  omega

private def WaitingDisk.word {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} (D : WaitingDisk P T) : List (LiftedVertex N) :=
  List.ofFn (fun i => (D.d i).fst)

private structure FaceExpansion {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (D : WaitingDisk P T) where
  x : ContactFaceBase P
  hx : x.val ∈ D.S
  hCsub : contactFace P x ⊆ D.S
  hClCsub : closure (contactFace P x) ⊆ closure D.S
  he0 : sphereContactArc P (D.d ⟨0,D.pos⟩) ⊆ frontier (contactFace P x)
  u : contactFaceVertices P x
  hu : u.val = (D.d ⟨0,D.pos⟩).fst
  p : (contactFaceBoundaryGraph P x).Walk u u
  hp : p.IsCycle
  hsecond : p.snd.val = (D.d ⟨0,D.pos⟩).snd
  hthree : 3 ≤ p.length
  hbound : p.length ≤ N
  hcard : p.length = (contactFaceVertices P x).ncard
  hL : 0 < p.length
  v : Fin p.length → LiftedVertex N
  hget : ∀ i, v i = (p.getVert i.val).val
  hinj : Function.Injective v
  hrange : Set.range v = contactFaceVertices P x
  hproj : Function.Injective (fun i => (v i).1)
  hstep : ∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))
  hlookup : ∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
    (liftedContactGraph P.val).Adj a b ↔ ∃ i,
      (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a)
  f : Fin p.length → ContactDart P
  hends : ∀ i, (f i).fst = v i ∧ (f i).snd = v (finRotate p.length i)
  hfhead : ∀ i, (f i).snd = (f (finRotate p.length i)).fst
  hfirst : f ⟨0,hL⟩ = D.d ⟨0,D.pos⟩
  F : AddCircle (p.length : ℝ) → UnitSphere (Space 3)
  hF : Topology.IsClosedEmbedding F
  hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t
  hfront : Set.range F = frontier (contactFace P x)
  hvertex : ∀ i, F (cyclicIntervalPoint i 0) = liftedSpherePoint P (v i)
  q : ℕ
  hq : 2 ≤ q
  hqbounds : q ≤ p.length ∧ q ≤ D.n
  s : Fin q → Fin p.length
  old : Fin q → Fin D.n
  hs : StrictMono s
  hv : StrictMono old
  hs0 : s ⟨0,by omega⟩ = ⟨0,hL⟩
  hs1 : s ⟨1,by omega⟩ = ⟨1,by omega⟩
  hv0 : old ⟨0,by omega⟩ = ⟨0,D.pos⟩
  hv1 : old ⟨1,by omega⟩ = ⟨1,by have := D.hn; omega⟩
  hmatch : ∀ i, F (cyclicIntervalPoint (s i) 0) = D.Φ (cyclicIntervalPoint (old i) 0)
  hcoverFace : ∀ j, F (cyclicIntervalPoint j 0) ∈ Set.range D.Φ ↔ ∃ i, s i = j
  hcoverParent : ∀ j, D.Φ (cyclicIntervalPoint j 0) ∈ Set.range F ↔ ∃ i, old i = j
  hsc : StrictMono (Fin.snoc (fun i => (s i).val) p.length)
  hvc : StrictMono (Fin.snoc (fun i => (old i).val) D.n)
  hdiagram : ∀ i : Fin (q+1),
    F ((((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (p.length : ℝ)) =
    D.Φ ((((Fin.snoc (fun j : Fin q => (old j).val) D.n : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (D.n : ℝ))
  k : ℕ
  gap : Fin k → WaitingDisk P T
  ends : Fin k → ((ℕ × ℕ) × (ℕ × ℕ))
  r : Fin k → Fin p.length
  l : Fin k → ℕ
  a : Fin k → unitInterval → UnitSphere (Space 3)
  hl : ∀ i, 0 < l i
  hlL : ∀ i, l i < p.length
  hr : ∀ i, (r i).val = (ends i).1.1
  hlen : ∀ i, l i = (ends i).2.1-(ends i).1.1
  ha : ∀ i, Topology.IsClosedEmbedding (a i)
  hformula : ∀ i t, a i t = cyclicPrefixArc F (l i) (r i) t
  harcFront : ∀ i, Set.range (a i) ⊆ frontier (contactFace P x)
  hinter : ∀ i, closure (gap i).S ∩ closure (contactFace P x) = Set.range (a i)
  hgapAvoid : ∀ i, Disjoint (gap i).S (closure (contactFace P x))
  hgapClosedAvoid : ∀ i, Disjoint (closure (gap i).S) (contactFace P x)
  hword : ∀ i, (gap i).word = Census.gapBoundaryWord D.word
    (List.ofFn (fun j => (f j).fst) ++ [(D.d ⟨0,D.pos⟩).fst]) (ends i).1 (ends i).2
  hentries : List.ofFn ends = Census.gapBoundaryEntries D.word
    (List.ofFn (fun j => (f j).fst) ++ [(D.d ⟨0,D.pos⟩).fst])
    (List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (old j).val) D.n : Fin (q+1) → ℕ) i.succ)))
  hwords : List.ofFn (fun i => (gap i).word) = Census.gapBoundaryWords D.word
    (List.ofFn (fun j => (f j).fst) ++ [(D.d ⟨0,D.pos⟩).fst])
    (List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (old j).val) D.n : Fin (q+1) → ℕ) i.succ)))
  hsub : ∀ i, (gap i).S ⊆ D.S ∧ closure (gap i).S ⊆ closure D.S
  hdis : Pairwise (fun i j => Disjoint (gap i).S (gap j).S)
  hcover : ∀ z, (∃ i, z ∈ (gap i).S) ↔ z ∈ D.S \ closure (contactFace P x)
  hcomponent : ∀ i, ∀ z ∈ (gap i).S, connectedComponentIn (D.S \ closure (contactFace P x)) z = (gap i).S
  hclosed : ∀ z, z ∈ closure D.S ↔ z ∈ closure (contactFace P x) ∨ ∃ i, z ∈ closure (gap i).S

private def FaceExpansion.children {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} {D : WaitingDisk P T} (E : FaceExpansion P T D) :=
  List.ofFn E.gap

private structure PeelingState {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) where
  done : List (ContactFaceBase P)
  waiting : List (WaitingDisk P T)

private structure PartitionInvariant {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (S₀ : Set (UnitSphere (Space 3)))
    (s : PeelingState P T) : Prop where
  waiting_sub : ∀ D ∈ s.waiting, D.S ⊆ S₀
  done_sub : ∀ x ∈ s.done, contactFace P x ⊆ S₀
  waiting_pair : s.waiting.Pairwise (fun D E => Disjoint D.S E.S)
  done_nodup : (s.done.map (contactFace P)).Nodup
  separate : ∀ x ∈ s.done, ∀ D ∈ s.waiting, Disjoint (contactFace P x) D.S
  closed_cover : ∀ z, z ∈ closure S₀ ↔
    (∃ x ∈ s.done, z ∈ closure (contactFace P x)) ∨ ∃ D ∈ s.waiting, z ∈ closure D.S
  open_cover : ∀ z, z ∈ S₀ ∧ z ∉ sphereContactTrace P ↔
    (∃ x ∈ s.done, z ∈ contactFace P x) ∨ ∃ D ∈ s.waiting, z ∈ D.S ∧ z ∉ sphereContactTrace P
  waiting_cover : ∀ z, (∃ D ∈ s.waiting, z ∈ D.S) ↔
    z ∈ S₀ ∧ ∀ x ∈ s.done, z ∉ closure (contactFace P x)

private theorem exists_waiting_disk_expansion {N : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (D : WaitingDisk P T) : Nonempty (FaceExpansion P T D) := by
  obtain ⟨x,⟨hx,hCsub,hClCsub,he0⟩,u,hu,p,⟨hp,hsecond,hthree,hboundFace,hcard⟩,hL,v,
    ⟨hget,hinj,hrange,hproj,hstep,hlookup⟩,f,⟨hends,hfhead,hfirst⟩,F,⟨hF,hmark,hfront,hvertex⟩,
    _hFaceLength,q,hq,hqbounds,s,old,⟨hs,hv,hs0,hs1,hv0,hv1⟩,hmatch,hcoverFace,hcoverParent,hsc,hvc,hdiagram,
    k,ends,m,hm,dg,Φg,cg,Ug,G,Bg,Hg,r,l,a,hDisk,hGap,hentries,hwords,_hNatWords,hsub,hdis,hcover,hcomponent,hclosed⟩ :=
    exists_contact_disk_expansion P hc0 hstar D.hn D.d D.hhead D.Φ D.hmark D.c D.hc D.hseg T D.hTΦ
      D.U D.hUoff D.hUbounded D.hUcomponent D.S D.hSdef D.hoS D.hS D.hfS
      F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
  let gap (i : Fin k) : WaitingDisk P T := {
    n := m i, hn := hm i, d := dg i, Φ := Φg i, c := cg i, U := Ug i, S := G i, B := Bg i, H := Hg i,
    hhead := (hDisk i).1,
    hinj := (hDisk i).2.1,
    hΦ := (hDisk i).2.2.1,
    hmark := (hDisk i).2.2.2.1,
    hc := (hDisk i).2.2.2.2.1,
    hseg := (hDisk i).2.2.2.2.2.1,
    hTΦ := (hDisk i).2.2.2.2.2.2.1,
    hoU := (hDisk i).2.2.2.2.2.2.2.1,
    hUconn := (hDisk i).2.2.2.2.2.2.2.2.1,
    hUcompact := (hDisk i).2.2.2.2.2.2.2.2.2.1,
    hUfront := (hDisk i).2.2.2.2.2.2.2.2.2.2.1,
    hUint := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.1,
    hUchar := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.1,
    hUoff := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hUbounded := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hUcomponent := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hSdef := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hoS := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hS := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hfS := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hBopen := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hBsphere := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hBclock := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHvalue := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHopen := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHsphere := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHclock := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpole := (hDisk i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  exact ⟨{
    x := x, hx := hx, hCsub := hCsub, hClCsub := hClCsub, he0 := he0,
    u := u, hu := hu, p := p, hp := hp, hsecond := hsecond, hthree := hthree,
    hbound := hboundFace, hcard := hcard, hL := hL, v := v, hget := hget,
    hinj := hinj, hrange := hrange, hproj := hproj, hstep := hstep, hlookup := hlookup,
    f := f, hends := hends, hfhead := hfhead, hfirst := hfirst, F := F, hF := hF,
    hmark := hmark, hfront := hfront, hvertex := hvertex,
    q := q, hq := hq, hqbounds := hqbounds, s := s, old := old,
    hs := hs, hv := hv, hs0 := hs0, hs1 := hs1, hv0 := hv0, hv1 := hv1,
    hmatch := hmatch, hcoverFace := hcoverFace, hcoverParent := hcoverParent,
    hsc := hsc, hvc := hvc, hdiagram := hdiagram,
    k := k, gap := gap, ends := ends, r := r, l := l, a := a,
    hl := fun i => (hGap i).1,
    hlL := fun i => (hGap i).2.1,
    hr := fun i => (hGap i).2.2.1,
    hlen := fun i => (hGap i).2.2.2.1,
    ha := fun i => (hGap i).2.2.2.2.1,
    hformula := fun i => (hGap i).2.2.2.2.2.1,
    harcFront := fun i => (hGap i).2.2.2.2.2.2.1,
    hinter := fun i => (hGap i).2.2.2.2.2.2.2.1,
    hgapAvoid := fun i => (hGap i).2.2.2.2.2.2.2.2.1,
    hgapClosedAvoid := fun i => (hGap i).2.2.2.2.2.2.2.2.2.1,
    hword := fun i => (hGap i).2.2.2.2.2.2.2.2.2.2,
    hentries := hentries, hwords := hwords, hsub := hsub, hdis := hdis,
    hcover := hcover, hcomponent := hcomponent, hclosed := hclosed }⟩

private theorem FaceExpansion.mem_children {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} {D : WaitingDisk P T}
    (E : FaceExpansion P T D) (G : WaitingDisk P T) :
    G ∈ E.children ↔ ∃ i, E.gap i = G := List.mem_ofFn

private theorem FaceExpansion.children_pair {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} {D : WaitingDisk P T}
    (E : FaceExpansion P T D) : E.children.Pairwise (fun G H => Disjoint G.S H.S) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  exact E.hdis (ne_of_lt hij)

private theorem FaceExpansion.children_closed_cover {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} {D : WaitingDisk P T}
    (E : FaceExpansion P T D) (z : UnitSphere (Space 3)) :
    z ∈ closure D.S ↔ z ∈ closure (contactFace P E.x) ∨ ∃ G ∈ E.children, z ∈ closure G.S := by
  rw [E.hclosed]
  constructor
  · rintro (hz | ⟨i,hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨E.gap i,(E.mem_children _).mpr ⟨i,rfl⟩,hz⟩
  · rintro (hz | ⟨G,hG,hz⟩)
    · exact Or.inl hz
    · obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
      exact Or.inr ⟨i,hz⟩

private theorem FaceExpansion.children_open_cover {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} {D : WaitingDisk P T}
    (E : FaceExpansion P T D) (z : UnitSphere (Space 3)) :
    (z ∈ D.S ∧ z ∉ sphereContactTrace P) ↔
      z ∈ contactFace P E.x ∨ ∃ G ∈ E.children, z ∈ G.S ∧ z ∉ sphereContactTrace P := by
  constructor
  · rintro ⟨hz,hzt⟩
    by_cases hzc : z ∈ closure (contactFace P E.x)
    · exact Or.inl (closure_contactFace_inter_complement P E.x ⟨hzc,hzt⟩)
    · obtain ⟨i,hi⟩ := (E.hcover z).mpr ⟨hz,hzc⟩
      exact Or.inr ⟨E.gap i,(E.mem_children _).mpr ⟨i,rfl⟩,hi,hzt⟩
  · rintro (hz | ⟨G,hG,hz,hzt⟩)
    · exact ⟨E.hCsub hz,contactFace_subset_complement P E.x hz⟩
    · obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
      exact ⟨(E.hsub i).1 hz,hzt⟩

private theorem initial_partition {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (D : WaitingDisk P T) :
    PartitionInvariant P T D.S ⟨[],[D]⟩ := by
  refine ⟨?_,?_,List.pairwise_singleton _ _,List.nodup_nil,?_,?_,?_,?_⟩
  · intro G hG
    have hGD : G = D := List.mem_singleton.mp hG
    subst G
    exact Set.Subset.refl _
  · intro x hx
    exact False.elim (List.not_mem_nil hx)
  · intro x hx
    exact False.elim (List.not_mem_nil hx)
  · intro z
    constructor
    · intro hz
      exact Or.inr ⟨D,(List.mem_singleton_self _),hz⟩
    · rintro (⟨x,hx,_⟩ | ⟨G,hG,hz⟩)
      · exact False.elim (List.not_mem_nil hx)
      · exact List.mem_singleton.mp hG ▸ hz
  · intro z
    constructor
    · intro hz
      exact Or.inr ⟨D,(List.mem_singleton_self _),hz⟩
    · rintro (⟨x,hx,_⟩ | ⟨G,hG,hz⟩)
      · exact False.elim (List.not_mem_nil hx)
      · exact List.mem_singleton.mp hG ▸ hz

  · intro z
    constructor
    · rintro ⟨G,hG,hz⟩
      have hGD : G = D := List.mem_singleton.mp hG
      subst G
      exact ⟨hz,fun _ hx => False.elim (List.not_mem_nil hx)⟩
    · rintro ⟨hz,_⟩
      exact ⟨D,(List.mem_singleton_self _),hz⟩

private theorem partition_after_expansion {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (S₀ : Set (UnitSphere (Space 3)))
    (done : List (ContactFaceBase P)) (D : WaitingDisk P T) (rest : List (WaitingDisk P T))
    (hI : PartitionInvariant P T S₀ ⟨done,D::rest⟩) (E : FaceExpansion P T D) :
    PartitionInvariant P T S₀ ⟨done++[E.x],E.children++rest⟩ ∧
      contactFace P E.x ∉ done.map (contactFace P) := by
  have hDsub := hI.waiting_sub D List.mem_cons_self
  obtain ⟨hDrest,hRestPair⟩ := List.pairwise_cons.mp hI.waiting_pair
  have hFresh : contactFace P E.x ∉ done.map (contactFace P) := by
    intro hmem
    obtain ⟨x,hx,hEq⟩ := List.mem_map.mp hmem
    have hDis := hI.separate x hx D List.mem_cons_self
    exact Set.disjoint_left.mp hDis (hEq.symm ▸ contactFace_self_mem P E.x) E.hx
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,hFresh⟩
  · intro G hG
    rcases List.mem_append.mp hG with hG | hG
    · obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
      exact (E.hsub i).1.trans hDsub
    · exact hI.waiting_sub G (List.mem_cons_of_mem _ hG)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hI.done_sub x hx
    · have hxE : x = E.x := List.mem_singleton.mp hx
      subst x
      exact E.hCsub.trans hDsub
  · apply List.pairwise_append.mpr
    refine ⟨E.children_pair,hRestPair,?_⟩
    intro G hG H hH
    obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
    exact (hDrest H hH).mono_left (E.hsub i).1
  · rw [List.map_append,List.map_singleton]
    simpa only [List.concat_eq_append] using (List.Nodup.concat hFresh hI.done_nodup)
  · intro x hx G hG
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hG with hG | hG
      · obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
        exact (hI.separate x hx D List.mem_cons_self).mono_right (E.hsub i).1
      · exact hI.separate x hx G (List.mem_cons_of_mem _ hG)
    · have hxE : x = E.x := List.mem_singleton.mp hx
      subst x
      rcases List.mem_append.mp hG with hG | hG
      · obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
        exact ((E.hgapAvoid i).mono_right subset_closure).symm
      · exact (hDrest G hG).mono_left E.hCsub
  · intro z
    constructor
    · intro hz
      rcases (hI.closed_cover z).mp hz with ⟨x,hx,hz⟩ | ⟨G,hG,hz⟩
      · exact Or.inl ⟨x,List.mem_append_left _ hx,hz⟩
      · rcases List.mem_cons.mp hG with hGD | hG
        · subst G
          rcases (E.children_closed_cover z).mp hz with hzC | ⟨H,hH,hzH⟩
          · exact Or.inl ⟨E.x,List.mem_append_right _ (List.mem_singleton_self _),hzC⟩
          · exact Or.inr ⟨H,List.mem_append_left _ hH,hzH⟩
        · exact Or.inr ⟨G,List.mem_append_right _ hG,hz⟩
    · rintro (⟨x,hx,hz⟩ | ⟨G,hG,hz⟩)
      · rcases List.mem_append.mp hx with hx | hx
        · exact (hI.closed_cover z).mpr (Or.inl ⟨x,hx,hz⟩)
        · have hxE : x = E.x := List.mem_singleton.mp hx
          subst x
          exact (hI.closed_cover z).mpr (Or.inr ⟨D,List.mem_cons_self,E.hClCsub hz⟩)
      · rcases List.mem_append.mp hG with hG | hG
        · obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
          exact (hI.closed_cover z).mpr (Or.inr ⟨D,List.mem_cons_self,(E.hsub i).2 hz⟩)
        · exact (hI.closed_cover z).mpr (Or.inr ⟨G,List.mem_cons_of_mem _ hG,hz⟩)
  · intro z
    constructor
    · intro hz
      rcases (hI.open_cover z).mp hz with ⟨x,hx,hz⟩ | ⟨G,hG,hz,hzt⟩
      · exact Or.inl ⟨x,List.mem_append_left _ hx,hz⟩
      · rcases List.mem_cons.mp hG with hGD | hG
        · subst G
          rcases (E.children_open_cover z).mp ⟨hz,hzt⟩ with hzC | ⟨H,hH,hzH,hzt⟩
          · exact Or.inl ⟨E.x,List.mem_append_right _ (List.mem_singleton_self _),hzC⟩
          · exact Or.inr ⟨H,List.mem_append_left _ hH,hzH,hzt⟩
        · exact Or.inr ⟨G,List.mem_append_right _ hG,hz,hzt⟩
    · rintro (⟨x,hx,hz⟩ | ⟨G,hG,hz,hzt⟩)
      · rcases List.mem_append.mp hx with hx | hx
        · exact (hI.open_cover z).mpr (Or.inl ⟨x,hx,hz⟩)
        · have hxE : x = E.x := List.mem_singleton.mp hx
          subst x
          exact (hI.open_cover z).mpr (Or.inr ⟨D,List.mem_cons_self,E.hCsub hz,
            contactFace_subset_complement P E.x hz⟩)
      · rcases List.mem_append.mp hG with hG | hG
        · obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
          exact (hI.open_cover z).mpr (Or.inr ⟨D,List.mem_cons_self,(E.hsub i).1 hz,hzt⟩)
        · exact (hI.open_cover z).mpr (Or.inr ⟨G,List.mem_cons_of_mem _ hG,hz,hzt⟩)

  · intro z
    constructor
    · rintro ⟨G,hG,hz⟩
      rcases List.mem_append.mp hG with hG | hG
      · obtain ⟨i,rfl⟩ := (E.mem_children G).mp hG
        obtain ⟨hzS,hOld⟩ := (hI.waiting_cover z).mp ⟨D,List.mem_cons_self,(E.hsub i).1 hz⟩
        refine ⟨hzS,?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hOld x hx
        · have hxE : x = E.x := List.mem_singleton.mp hx
          subst x
          exact fun hcl => Set.disjoint_left.mp (E.hgapAvoid i) hz hcl
      · obtain ⟨hzS,hOld⟩ := (hI.waiting_cover z).mp ⟨G,List.mem_cons_of_mem _ hG,hz⟩
        refine ⟨hzS,?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hOld x hx
        · have hxE : x = E.x := List.mem_singleton.mp hx
          subst x
          exact fun hcl => Set.disjoint_left.mp ((hDrest G hG).mono_left E.hCsub |>.closure_left G.hoS) hcl hz
    · rintro ⟨hzS,hAvoid⟩
      have hOld : ∀ x ∈ done, z ∉ closure (contactFace P x) :=
        fun x hx => hAvoid x (List.mem_append_left _ hx)
      obtain ⟨G,hG,hzG⟩ := (hI.waiting_cover z).mpr ⟨hzS,hOld⟩
      rcases List.mem_cons.mp hG with hGD | hG
      · subst G
        have hNew := hAvoid E.x (List.mem_append_right _ (List.mem_singleton_self _))
        obtain ⟨i,hi⟩ := (E.hcover z).mpr ⟨hzG,hNew⟩
        exact ⟨E.gap i,List.mem_append_left _ ((E.mem_children _).mpr ⟨i,rfl⟩),hi⟩
      · exact ⟨G,List.mem_append_right _ hG,hzG⟩

private def PeelingState.remaining {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} (s : PeelingState P T) :
    Set (Set (UnitSphere (Space 3))) :=
  {C | C ∈ Set.range (contactFace P) ∧ C ∉ s.done.map (contactFace P)}

private def PeelingTransition {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} (s s' : PeelingState P T)
    (x : ContactFaceBase P) (E : Σ D : WaitingDisk P T, FaceExpansion P T D) : Prop :=
  x = E.2.x ∧ ∃ rest, s.waiting = E.1::rest ∧
    s'.waiting = E.2.children++rest ∧ s'.done = s.done++[E.2.x]

private theorem remaining_after_expansion {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (done : List (ContactFaceBase P))
    (D : WaitingDisk P T) (rest : List (WaitingDisk P T)) (E : FaceExpansion P T D) :
    (PeelingState.mk (done++[E.x]) (E.children++rest)).remaining =
      (PeelingState.mk done (D::rest)).remaining \ {contactFace P E.x} := by
  ext C
  simp only [PeelingState.remaining,Set.mem_ofPred_eq,List.map_append,List.map_singleton,
    List.mem_append,List.mem_singleton,not_or,Set.mem_sdiff,Set.mem_singleton_iff,and_assoc]

private theorem exists_partition_history {N : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (D₀ : WaitingDisk P T) :
    ∃ M, M ≤ (Set.range (contactFace P)).ncard ∧
    ∃ states : Fin (M+1) → PeelingState P T,
    ∃ faces : Fin M → ContactFaceBase P,
    ∃ expansions : Fin M → (Σ D : WaitingDisk P T, FaceExpansion P T D),
      states 0 = ⟨[],[D₀]⟩ ∧ (states (Fin.last M)).waiting = [] ∧
      (∀ i, PartitionInvariant P T D₀.S (states i)) ∧
      ∀ i, PeelingTransition (states i.castSucc) (states i.succ) (faces i) (expansions i) := by
  let rank (s : PeelingState P T) := s.remaining.ncard
  let valid := PartitionInvariant P T D₀.S
  let terminal (s : PeelingState P T) := s.waiting = []
  have hFinite := finite_range_contactFace P hc0 hstar
  have hnext (s : PeelingState P T) (hs : valid s) : terminal s ∨
      ∃ s' x e, valid s' ∧ rank s' < rank s ∧ PeelingTransition s s' x e := by
    rcases s with ⟨done,waiting⟩
    cases waiting with
    | nil => exact Or.inl rfl
    | cons D rest =>
      obtain ⟨E⟩ := exists_waiting_disk_expansion P hc0 hstar T F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch D
      obtain ⟨hValid,hFresh⟩ := partition_after_expansion P T D₀.S done D rest hs E
      let next : PeelingState P T := ⟨done++[E.x],E.children++rest⟩
      have hmem : contactFace P E.x ∈ (PeelingState.mk done (D::rest)).remaining :=
        ⟨⟨E.x,rfl⟩,hFresh⟩
      have hRemainingFinite : (PeelingState.mk done (D::rest)).remaining.Finite :=
        hFinite.subset (fun _ h => h.1)
      have hRank : rank next < rank ⟨done,D::rest⟩ := by
        change next.remaining.ncard < (PeelingState.mk done (D::rest)).remaining.ncard
        rw [show next.remaining = (PeelingState.mk done (D::rest)).remaining \ {contactFace P E.x} from
          remaining_after_expansion P T done D rest E]
        exact Set.ncard_sdiff_singleton_lt_of_mem hmem hRemainingFinite
      exact Or.inr ⟨next,E.x,⟨D,E⟩,hValid,hRank,rfl,rest,rfl,rfl,rfl⟩
  obtain ⟨M,hM,states,faces,expansions,hStart,hLast,hValid,hStep⟩ :=
    exists_finite_descending_path rank valid terminal PeelingTransition hnext
      (PeelingState.mk [] [D₀]) (initial_partition P T D₀)
  have hRankInitial : rank (PeelingState.mk [] [D₀]) = (Set.range (contactFace P)).ncard := by
    apply congrArg Set.ncard
    ext C
    change (C ∈ Set.range (contactFace P) ∧ C ∉ ([] : List (ContactFaceBase P)).map (contactFace P)) ↔ _
    simp only [List.map_nil,List.not_mem_nil,not_false_eq_true,and_true]
  exact ⟨M,hRankInitial ▸ hM,states,faces,expansions,hStart,hLast,hValid,fun i => (hStep i).1⟩

private theorem waiting_boundary_of_exposed {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (D₀ : WaitingDisk P T)
    (s : PeelingState P T) (hI : PartitionInvariant P T D₀.S s)
    (w : LiftedVertex N)
    (hOld : w ∈ Set.range (fun i => (D₀.d i).fst) ∨ ∃ x ∈ s.done, w ∈ contactFaceVertices P x)
    (D : WaitingDisk P T) (hD : D ∈ s.waiting) :
    liftedSpherePoint P w ∈ closure D.S ↔ w ∈ Set.range (fun i => (D.d i).fst) := by
  have hNotOpen : liftedSpherePoint P w ∉ D.S := by
    rcases hOld with hOld | ⟨x,hx,hw⟩
    · have hfront : liftedSpherePoint P w ∈ frontier D₀.S := by
        rw [D₀.hfS]
        exact (liftedSpherePoint_mem_marked_curve_iff P D₀.pos D₀.d D₀.hhead D₀.Φ D₀.hmark w).mpr hOld
      rw [D₀.hoS.frontier_eq] at hfront
      exact fun h => hfront.2 (hI.waiting_sub D hD h)
    · have hcl : liftedSpherePoint P w ∈ closure (contactFace P x) :=
        frontier_subset_closure ((mem_contactFaceVertices P x w).mp hw)
      exact fun h => Set.disjoint_left.mp ((hI.separate x hx D hD).closure_left D.hoS) hcl h
  constructor
  · intro hz
    have hfront : liftedSpherePoint P w ∈ frontier D.S := by
      rw [D.hoS.frontier_eq]
      exact ⟨hz,hNotOpen⟩
    rw [D.hfS] at hfront
    exact (liftedSpherePoint_mem_marked_curve_iff P D.pos D.d D.hhead D.Φ D.hmark w).mp hfront
  · intro hw
    have hfront : liftedSpherePoint P w ∈ frontier D.S := by
      rw [D.hfS]
      exact (liftedSpherePoint_mem_marked_curve_iff P D.pos D.d D.hhead D.Φ D.hmark w).mpr hw
    exact frontier_subset_closure hfront

private theorem terminal_actual_face_cover {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (S₀ : Set (UnitSphere (Space 3)))
    (s : PeelingState P T) (hI : PartitionInvariant P T S₀ s) (hEmpty : s.waiting = [])
    (x : ContactFaceBase P) :
    x.val ∈ S₀ ↔ ∃ y ∈ s.done, contactFace P y = contactFace P x := by
  constructor
  · intro hx
    rcases (hI.open_cover x.val).mp ⟨hx,x.property⟩ with ⟨y,hy,hxy⟩ | ⟨D,hD,_⟩
    · exact ⟨y,hy,contactFace_eq_of_mem P y x hxy⟩
    · rw [hEmpty] at hD
      exact False.elim (List.not_mem_nil hD)
  · rintro ⟨y,hy,hEq⟩
    exact hI.done_sub y hy (hEq.symm ▸ contactFace_self_mem P x)

private theorem history_done_length {N M : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (D₀ : WaitingDisk P T)
    (states : Fin (M+1) → PeelingState P T) (faces : Fin M → ContactFaceBase P)
    (expansions : Fin M → (Σ D : WaitingDisk P T, FaceExpansion P T D))
    (hStart : states 0 = ⟨[],[D₀]⟩)
    (hStep : ∀ i, PeelingTransition (states i.castSucc) (states i.succ) (faces i) (expansions i)) :
    ∀ i, (states i).done.length = i.val := by
  apply Fin.induction
  · rw [hStart]
    rfl
  · intro i ih
    obtain ⟨_hFace,_rest,_hWait,_hNext,hDone⟩ := hStep i
    rw [hDone,List.length_append,List.length_singleton,ih]
    rfl

private theorem exists_indexed_partition_history {N : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (D₀ : WaitingDisk P T) :
    ∃ M, (0 < M ∧ M ≤ (Set.range (contactFace P)).ncard) ∧
    ∃ A : ℕ, ∃ store : Fin A → WaitingDisk P T, Function.Injective store ∧
    ∃ root : Fin A, store root = D₀ ∧
    ∃ waiting : Fin (M+1) → List (Fin A),
    ∃ done : Fin (M+1) → List (ContactFaceBase P),
      waiting 0 = [root] ∧ done 0 = [] ∧ waiting (Fin.last M) = [] ∧
      (∀ t, PartitionInvariant P T D₀.S ⟨done t,(waiting t).map store⟩) ∧
      (∀ t, (done t).length = t.val) ∧
      (∀ i, ∃ t, store i ∈ (waiting t).map store) ∧
      ∀ t : Fin M, ∃ current : Fin A, ∃ rest : List (Fin A),
        waiting t.castSucc = current::rest ∧
        ∃ E : FaceExpansion P T (store current), ∃ children : Fin E.k → Fin A,
          (∀ i, store (children i) = E.gap i) ∧
          waiting t.succ = List.ofFn children++rest ∧ done t.succ = done t.castSucc++[E.x] := by
  classical
  obtain ⟨M,hM,states,faces,expansions,hStart,hLast,hValid,hStep⟩ :=
    exists_partition_history P hc0 hstar T F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch D₀
  have hPositive : 0 < M := by
    by_contra hnot
    have hZero : M = 0 := Nat.eq_zero_of_not_pos hnot
    subst M
    have hlast0 : (states 0).waiting = [] := hLast
    rw [hStart] at hlast0
    cases hlast0
  obtain ⟨A,store,hStoreInj,hStoreRange,waiting,hQueueMap⟩ :=
    exists_finite_queue_dictionary (fun t => (states t).waiting)
  have hMapInj : Function.Injective (List.map store) := List.map_injective_iff.mpr hStoreInj
  have hInitial : (waiting 0).map store = [D₀] := (hQueueMap 0).trans (congrArg PeelingState.waiting hStart)
  obtain ⟨root,initialTail,hInitialQueue,hStoreRoot,hTail⟩ := List.map_eq_cons_iff.mp hInitial
  have hTailNil : initialTail = [] := List.map_eq_nil_iff.mp hTail
  have hInitQueue : waiting 0 = [root] := by rw [hInitialQueue,hTailNil]
  have hInitDone : (states 0).done = [] := congrArg PeelingState.done hStart
  have hEmptyQueue : waiting (Fin.last M) = [] := List.map_eq_nil_iff.mp ((hQueueMap _).trans hLast)
  refine ⟨M,⟨hPositive,hM⟩,A,store,hStoreInj,root,hStoreRoot,waiting,(fun t => (states t).done),
    hInitQueue,hInitDone,hEmptyQueue,?_,history_done_length P T D₀ states faces expansions hStart hStep,?_,?_⟩
  · intro t
    rw [hQueueMap]
    exact hValid t
  · intro i
    obtain ⟨t,hi⟩ := (hStoreRange (store i)).mp ⟨i,rfl⟩
    exact ⟨t,(hQueueMap t).symm ▸ hi⟩
  · intro t
    have hTransition := hStep t
    rcases hExpansion : expansions t with ⟨D,E⟩
    rw [hExpansion] at hTransition
    obtain ⟨_hFace,tail,hOld,hNew,hDone⟩ := hTransition
    have hOldMap : (waiting t.castSucc).map store = D::tail := (hQueueMap _).trans hOld
    obtain ⟨current,rest,hCurrentQueue,hStoreCurrent,hRestMap⟩ := List.map_eq_cons_iff.mp hOldMap
    subst D
    have hChildLookup (i : Fin E.k) : ∃ j, store j = E.gap i := by
      apply (hStoreRange _).mpr
      refine ⟨t.succ,?_⟩
      rw [hNew]
      exact List.mem_append_left _ ((E.mem_children _).mpr ⟨i,rfl⟩)
    let children (i : Fin E.k) : Fin A := Classical.choose (hChildLookup i)
    have hStoreChildren (i : Fin E.k) : store (children i) = E.gap i := Classical.choose_spec (hChildLookup i)
    have hChildrenMap : (List.ofFn children).map store = E.children := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      exact hStoreChildren i
    refine ⟨current,rest,hCurrentQueue,E,children,hStoreChildren,?_,hDone⟩
    apply hMapInj
    rw [hQueueMap,List.map_append,hChildrenMap,hRestMap]
    exact hNew

private theorem waiting_component_after_processed {N : ℕ} (P : LinePacking 3 N)
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (S₀ : Set (UnitSphere (Space 3)))
    (s : PeelingState P T) (hI : PartitionInvariant P T S₀ s)
    (D : WaitingDisk P T) (hD : D ∈ s.waiting) (z : UnitSphere (Space 3)) (hz : z ∈ D.S) :
    connectedComponentIn (S₀ \ ⋃ x ∈ s.done, closure (contactFace P x)) z = D.S := by
  let cells (i : Fin s.waiting.length) := (s.waiting.get i).S
  have hOpen : ∀ i, IsOpen (cells i) := fun i => (s.waiting.get i).hoS
  have hConn : ∀ i, IsPreconnected (cells i) := fun i => (s.waiting.get i).hS.isPreconnected
  have hDis : Pairwise (fun i j => Disjoint (cells i) (cells j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hI.waiting_pair.rel_get_of_lt hlt
    · exact (hI.waiting_pair.rel_get_of_lt hgt).symm
  have hUnion : (⋃ i, cells i) = S₀ \ ⋃ x ∈ s.done, closure (contactFace P x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hyS,hAvoid⟩ := (hI.waiting_cover y).mp ⟨s.waiting.get i,List.get_mem _ _,hi⟩
      refine ⟨hyS,?_⟩
      intro hcl
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hcl
      obtain ⟨hx,hycl⟩ := Set.mem_iUnion.mp hx
      exact hAvoid x hx hycl
    · rintro ⟨hyS,hAvoid⟩
      have hOld : ∀ x ∈ s.done, y ∉ closure (contactFace P x) := by
        intro x hx hy
        exact hAvoid (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,hy⟩⟩)
      obtain ⟨G,hG,hyG⟩ := (hI.waiting_cover y).mpr ⟨hyS,hOld⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hG
      exact Set.mem_iUnion.mpr ⟨i,hyG⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hD
  rw [← hUnion]
  exact connectedComponentIn_iUnion_of_isOpen_pairwise_disjoint cells hOpen hDis hConn i hz

private theorem FaceExpansion.named_words {N : ℕ} {P : LinePacking 3 N}
    {T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ} {D : WaitingDisk P T}
    (E : FaceExpansion P T D) (η : LiftedVertex N → ℕ) :
    List.ofFn (fun i => List.ofFn (fun j => η ((E.gap i).d j).fst)) =
      Census.gapDisks (D.word.map η)
        ((List.ofFn (fun j => (E.f j).fst) ++ [(D.d ⟨0,D.pos⟩).fst]).map η)
        (List.ofFn (fun i : Fin E.q =>
          ((Fin.snoc (fun j : Fin E.q => (E.s j).val) E.p.length : Fin (E.q+1) → ℕ) i.succ,
           (Fin.snoc (fun j : Fin E.q => (E.old j).val) D.n : Fin (E.q+1) → ℕ) i.succ))) := by
  have h := (congrArg (List.map (List.map η)) E.hwords).trans
    (Census.gapBoundaryWords_map_nat η D.word
      (List.ofFn (fun j => (E.f j).fst) ++ [(D.d ⟨0,D.pos⟩).fst]) _)
  simpa only [WaitingDisk.word,List.map_ofFn,Function.comp_def] using h

theorem exists_global_contact_peeling_with_supplied_charts {N n : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 3 ≤ n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ))
    (U : Set ℂ) (hUoff : U ⊆ (Set.range c)ᶜ) (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U)
    (S : Set (UnitSphere (Space 3))) (hSdef : S = T ⁻¹' ((↑) '' U))
    (hoS : IsOpen S) (hS : IsConnected S) (hfS : frontier S = Set.range Φ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
    (B₀ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hBopen : B₀ '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U})
    (hBsphere : B₀ '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c})
    (hBclock : ∀ y, (B₀ (standardDiskBoundaryPoint (n : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = c y)
    (H₀ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S)
    (hHvalue : ∀ z, (H₀ z).val = T.symm ((B₀ z).val : OnePoint ℂ))
    (hHopen : H₀ '' {z | ‖z.val‖ < 1} = {z : closure S | z.val ∈ S})
    (hHsphere : H₀ '' {z | ‖z.val‖ = 1} = {z : closure S | z.val ∈ Set.range Φ})
    (hHclock : ∀ y, (H₀ (standardDiskBoundaryPoint (n : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) y)).val = Φ y)
    (hpole : T.symm ∞ ∉ closure S)
 :
    ∃ M : ℕ, (0 < M ∧ M ≤ (Set.range (contactFace P)).ncard) ∧
    ∃ A : ℕ, ∃ root : Fin A,
    ∃ dn : Fin A → ℕ, ∃ hdn : ∀ i, 3 ≤ dn i,
    ∃ dd : ∀ i, Fin (dn i) → ContactDart P,
    ∃ dPhi : ∀ i, AddCircle (dn i : ℝ) → UnitSphere (Space 3),
    ∃ dc : ∀ i, AddCircle (dn i : ℝ) → ℂ,
    ∃ dU : Fin A → Set ℂ, ∃ dS : Fin A → Set (UnitSphere (Space 3)),
    ∃ dB : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (dU i),
    ∃ dH : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (dS i),
      (dn root = n ∧ HEq (dd root) d ∧ HEq (dPhi root) Φ ∧ HEq (dc root) c ∧ dU root = U ∧ dS root = S ∧ HEq (dB root) B₀ ∧ HEq (dH root) H₀) ∧
      (∀ i,
        (∀ j, (dd i j).snd = (dd i (finRotate (dn i) j)).fst) ∧
        Function.Injective (fun j => (dd i j).fst) ∧
        Topology.IsClosedEmbedding (dPhi i) ∧
        (∀ j t, dPhi i (cyclicIntervalPoint j t) = contactArcParam P (dd i j) t) ∧
        Topology.IsClosedEmbedding (dc i) ∧
        (∀ j, Set.range (fun t : unitInterval => dc i (cyclicIntervalPoint j t)) =
          segment ℝ (dc i (cyclicIntervalPoint j 0)) (dc i (cyclicIntervalPoint (finRotate (dn i) j) 0))) ∧
        (∀ y, T (dPhi i y) = (dc i y : OnePoint ℂ)) ∧
        IsOpen (dU i) ∧ IsConnected (dU i) ∧ IsCompact (closure (dU i)) ∧
        frontier (dU i) = Set.range (dc i) ∧ interior (closure (dU i)) = dU i ∧
        (∀ y, y ∉ Set.range (dc i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (dc i))ᶜ y) ↔ y ∈ dU i)) ∧
        dU i ⊆ (Set.range (dc i))ᶜ ∧ Bornology.IsBounded (dU i) ∧
        (∀ y ∈ dU i, connectedComponentIn (Set.range (dc i))ᶜ y = dU i) ∧
        dS i = T ⁻¹' ((↑) '' dU i) ∧ IsOpen (dS i) ∧ IsConnected (dS i) ∧ frontier (dS i) = Set.range (dPhi i) ∧
        dB i '' {z | ‖z.val‖ < 1} = {z : closure (dU i) | z.val ∈ dU i} ∧
        dB i '' {z | ‖z.val‖ = 1} = {z : closure (dU i) | z.val ∈ Set.range (dc i)} ∧
        (∀ y, (dB i (standardDiskBoundaryPoint (dn i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hdn i; omega : 0 < dn i))) y)).val = dc i y) ∧
        (∀ z, (dH i z).val = T.symm ((dB i z).val : OnePoint ℂ)) ∧
        dH i '' {z | ‖z.val‖ < 1} = {z : closure (dS i) | z.val ∈ dS i} ∧
        dH i '' {z | ‖z.val‖ = 1} = {z : closure (dS i) | z.val ∈ Set.range (dPhi i)} ∧
        (∀ y, (dH i (standardDiskBoundaryPoint (dn i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hdn i; omega : 0 < dn i))) y)).val = dPhi i y) ∧
        T.symm ∞ ∉ closure (dS i)) ∧
      (∀ i, dS i ⊆ S ∧ closure (dS i) ⊆ closure S) ∧
    ∃ waiting : Fin (M+1) → List (Fin A),
    ∃ done : Fin (M+1) → List (ContactFaceBase P),
      (waiting 0 = [root] ∧ done 0 = [] ∧ waiting (Fin.last M) = []) ∧
      (∀ t,
        (done t).length = t.val ∧ (done t |>.map (contactFace P)).Nodup ∧
        (waiting t |>.map dS).Pairwise Disjoint ∧
        (∀ x ∈ done t, contactFace P x ⊆ S) ∧
        (∀ x ∈ done t, ∀ i ∈ waiting t, Disjoint (contactFace P x) (dS i)) ∧
        (∀ z, z ∈ closure S ↔
          (∃ x ∈ done t, z ∈ closure (contactFace P x)) ∨ ∃ i ∈ waiting t, z ∈ closure (dS i)) ∧
        (∀ z, (z ∈ S ∧ z ∉ sphereContactTrace P) ↔
          (∃ x ∈ done t, z ∈ contactFace P x) ∨ ∃ i ∈ waiting t, z ∈ dS i ∧ z ∉ sphereContactTrace P) ∧
        (∀ z, (∃ i ∈ waiting t, z ∈ dS i) ↔ z ∈ S ∧ ∀ x ∈ done t, z ∉ closure (contactFace P x)) ∧
        (∀ i ∈ waiting t, ∀ z ∈ dS i,
          connectedComponentIn (S \ ⋃ x ∈ done t, closure (contactFace P x)) z = dS i) ∧
        ∀ w : LiftedVertex N,
          (w ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done t, w ∈ contactFaceVertices P x) →
          ∀ i ∈ waiting t, liftedSpherePoint P w ∈ closure (dS i) ↔
            w ∈ Set.range (fun j => (dd i j).fst)) ∧
      (∀ i, ∃ t, i ∈ waiting t) ∧
      (∀ x : ContactFaceBase P, x.val ∈ S ↔ ∃ y ∈ done (Fin.last M), contactFace P y = contactFace P x) ∧
      ∀ t : Fin M, ∃ current : Fin A, ∃ hCurrent : 3 ≤ dn current, ∃ rest : List (Fin A),
        waiting t.castSucc = current::rest ∧
    ∃ x : ContactFaceBase P,
    (x.val ∈ (dS current) ∧
    contactFace P x ⊆ (dS current) ∧
    closure (contactFace P x) ⊆ closure (dS current) ∧
    sphereContactArc P ((dd current) (⟨0,by omega⟩ : Fin (dn current))) ⊆ frontier (contactFace P x)) ∧
    ∃ u : contactFaceVertices P x,
    u.val = ((dd current) (⟨0,by omega⟩ : Fin (dn current))).fst ∧
    ∃ p : (contactFaceBoundaryGraph P x).Walk u u,
    (p.IsCycle ∧
    p.snd.val = ((dd current) (⟨0,by omega⟩ : Fin (dn current))).snd ∧
    3 ≤ p.length ∧
    p.length ≤ N ∧
    p.length = (contactFaceVertices P x).ncard) ∧
    ∃ hL : 0 < p.length,
    ∃ v : Fin p.length → LiftedVertex N,
    ((∀ i, v i = (p.getVert i.val).val) ∧
    Function.Injective v ∧
    Set.range v = contactFaceVertices P x ∧
    Function.Injective (fun i => (v i).1) ∧
    (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
    (∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
            (liftedContactGraph P.val).Adj a b ↔ ∃ i,
              (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a))) ∧
    ∃ f : Fin p.length → ContactDart P,
    ((∀ i, (f i).fst = v i ∧ (f i).snd = v (finRotate p.length i)) ∧
    (∀ i, (f i).snd = (f (finRotate p.length i)).fst) ∧
    f ⟨0,hL⟩ = ((dd current) (⟨0,by omega⟩ : Fin (dn current)))) ∧
    ∃ Fface : AddCircle (p.length : ℝ) → UnitSphere (Space 3),
    (Topology.IsClosedEmbedding Fface ∧
    (∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t) ∧
    Set.range Fface = frontier (contactFace P x) ∧
    (∀ i, Fface (cyclicIntervalPoint i 0) = liftedSpherePoint P (v i))) ∧
    (∃ hFaceLength : 3 ≤ p.length, ∃ q, ∃ hq : 2 ≤ q, (q ≤ p.length ∧ q ≤ (dn current)) ∧
    ∃ s : Fin q → Fin p.length, ∃ v : Fin q → Fin (dn current),
      (StrictMono s ∧ StrictMono v ∧
        s ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ s ⟨1,by omega⟩ = ⟨1,by omega⟩ ∧
        v ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ v ⟨1,by omega⟩ = ⟨1,by omega⟩) ∧
      (∀ i, Fface (cyclicIntervalPoint (s i) 0) = (dPhi current) (cyclicIntervalPoint (v i) 0)) ∧
      (∀ r : Fin p.length, Fface (cyclicIntervalPoint r 0) ∈ Set.range (dPhi current) ↔ ∃ i, s i = r) ∧
      (∀ j : Fin (dn current), (dPhi current) (cyclicIntervalPoint j 0) ∈ Set.range Fface ↔ ∃ i, v i = j) ∧
      StrictMono (Fin.snoc (fun i => (s i).val) p.length) ∧
      StrictMono (Fin.snoc (fun i => (v i).val) (dn current)) ∧
      (∀ i : Fin (q+1),
        Fface ((((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (p.length : ℝ)) =
        (dPhi current) ((((Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle ((dn current) : ℝ))) ∧
    let positions := List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i.succ))
    ∃ k : ℕ,
    ∃ ends : Fin k → ((ℕ × ℕ) × (ℕ × ℕ)),
    ∃ m : Fin k → ℕ, ∃ hm : ∀ i, 3 ≤ m i,
    ∃ dg : ∀ i, Fin (m i) → ContactDart P,
    ∃ Φg : ∀ i, AddCircle (m i : ℝ) → UnitSphere (Space 3),
    ∃ cg : ∀ i, AddCircle (m i : ℝ) → ℂ,
    ∃ Ug : Fin k → Set ℂ,
    ∃ G : Fin k → Set (UnitSphere (Space 3)),
    ∃ Bg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (Ug i),
    ∃ Hg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (G i),
    ∃ r : Fin k → Fin p.length, ∃ l : Fin k → ℕ,
    ∃ a : Fin k → unitInterval → UnitSphere (Space 3),
      (∀ i,
        (∀ j, (dg i j).snd = (dg i (finRotate (m i) j)).fst) ∧
        Function.Injective (fun j => (dg i j).fst) ∧
        Topology.IsClosedEmbedding (Φg i) ∧
        (∀ j t, Φg i (cyclicIntervalPoint j t) = contactArcParam P (dg i j) t) ∧
        Topology.IsClosedEmbedding (cg i) ∧
        (∀ j, Set.range (fun t : unitInterval => cg i (cyclicIntervalPoint j t)) =
          segment ℝ (cg i (cyclicIntervalPoint j 0)) (cg i (cyclicIntervalPoint (finRotate (m i) j) 0))) ∧
        (∀ y, T (Φg i y) = (cg i y : OnePoint ℂ)) ∧
        IsOpen (Ug i) ∧ IsConnected (Ug i) ∧ IsCompact (closure (Ug i)) ∧
        frontier (Ug i) = Set.range (cg i) ∧ interior (closure (Ug i)) = Ug i ∧
        (∀ y, y ∉ Set.range (cg i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (cg i))ᶜ y) ↔ y ∈ Ug i)) ∧
        Ug i ⊆ (Set.range (cg i))ᶜ ∧ Bornology.IsBounded (Ug i) ∧
        (∀ y ∈ Ug i, connectedComponentIn (Set.range (cg i))ᶜ y = Ug i) ∧
        G i = T ⁻¹' ((↑) '' Ug i) ∧ IsOpen (G i) ∧ IsConnected (G i) ∧ frontier (G i) = Set.range (Φg i) ∧
        Bg i '' {z | ‖z.val‖ < 1} = {z : closure (Ug i) | z.val ∈ Ug i} ∧
        Bg i '' {z | ‖z.val‖ = 1} = {z : closure (Ug i) | z.val ∈ Set.range (cg i)} ∧
        (∀ y, (Bg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = cg i y) ∧
        (∀ z, (Hg i z).val = T.symm ((Bg i z).val : OnePoint ℂ)) ∧
        Hg i '' {z | ‖z.val‖ < 1} = {z : closure (G i) | z.val ∈ G i} ∧
        Hg i '' {z | ‖z.val‖ = 1} = {z : closure (G i) | z.val ∈ Set.range (Φg i)} ∧
        (∀ y, (Hg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = Φg i y) ∧
        T.symm ∞ ∉ closure (G i)) ∧
      (∀ i,
        0 < l i ∧ l i < p.length ∧ (r i).val = (ends i).1.1 ∧ l i = (ends i).2.1-(ends i).1.1 ∧
        Topology.IsClosedEmbedding (a i) ∧
        (∀ t, a i t = cyclicPrefixArc Fface (l i) (r i) t) ∧
        Set.range (a i) ⊆ frontier (contactFace P x) ∧
        closure (G i) ∩ closure (contactFace P x) = Set.range (a i) ∧
        Disjoint (G i) (closure (contactFace P x)) ∧ Disjoint (closure (G i)) (contactFace P x) ∧
        List.ofFn (fun j => (dg i j).fst) = Census.gapBoundaryWord
          (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst])
          (ends i).1 (ends i).2) ∧
      List.ofFn ends = Census.gapBoundaryEntries
        (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]) positions ∧
      List.ofFn (fun i => List.ofFn (fun j => (dg i j).fst)) = Census.gapBoundaryWords
        (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]) positions ∧
      (∀ η : LiftedVertex N → ℕ,
        List.ofFn (fun i => List.ofFn (fun j => η (dg i j).fst)) = Census.gapDisks
          ((List.ofFn (fun j => ((dd current) j).fst)).map η)
          ((List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]).map η) positions) ∧
      (∀ i, G i ⊆ (dS current) ∧ closure (G i) ⊆ closure (dS current)) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
      (∀ z, (∃ i, z ∈ G i) ↔ z ∈ (dS current) \ closure (contactFace P x)) ∧
      (∀ i, ∀ z ∈ G i, connectedComponentIn ((dS current) \ closure (contactFace P x)) z = G i) ∧
      (∀ z, z ∈ closure (dS current) ↔ z ∈ closure (contactFace P x) ∨ ∃ i, z ∈ closure (G i)) ∧
      ∃ children : Fin k → Fin A,
        (∀ i, dn (children i) = m i ∧ HEq (dd (children i)) (dg i) ∧
          HEq (dPhi (children i)) (Φg i) ∧ HEq (dc (children i)) (cg i) ∧
          dU (children i) = Ug i ∧ dS (children i) = G i ∧
          HEq (dB (children i)) (Bg i) ∧ HEq (dH (children i)) (Hg i)) ∧
        waiting t.succ = List.ofFn children++rest ∧ done t.succ = done t.castSucc++[x] ∧
        ∀ η : LiftedVertex N → ℕ,
          (waiting t.succ).map (fun i => List.ofFn (fun j => η (dd i j).fst)) =
            Census.gapDisks ((List.ofFn (fun j => (dd current j).fst)).map η)
              ((List.ofFn (fun j => (f j).fst) ++ [(dd current ⟨0,by omega⟩).fst]).map η) positions ++
              rest.map (fun i => List.ofFn (fun j => η (dd i j).fst))
    ) := by
  classical
  let : Fact ((0 : ℝ) < (n : ℝ)) := ⟨Nat.cast_pos.mpr (by omega : 0 < n)⟩
  have hΦeq : Φ = fun y => T.symm (c y : OnePoint ℂ) := by
    funext y
    exact T.injective ((hTΦ y).trans (T.apply_symm_apply _).symm)
  have hΦ : Topology.IsClosedEmbedding Φ := by
    rw [hΦeq]
    apply (T.symm.continuous.comp (OnePoint.continuous_coe.comp hc.continuous)).isClosedEmbedding
    intro y z hyz
    exact hc.injective (OnePoint.coe_injective (T.symm.injective hyz))
  have hnp : 0 < n := by omega
  have hinc := contact_marked_curve_incidence P hnp d Φ hΦ hmark
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  have hUdata := (exists_supplied_marked_region_disk_charts hn c hc hseg Φ T hTΦ
    U hUne hUoff hUbounded hUcomponent S hSdef).1
  obtain ⟨hoU,hUconn,hUcompact,hUfront,hUint,hUchar⟩ := hUdata
  let D₀ : WaitingDisk P T := {
    n := n, hn := hn, d := d, hhead := hhead, hinj := hinc.2.1, Φ := Φ, hΦ := hΦ, hmark := hmark,
    c := c, hc := hc, hseg := hseg, hTΦ := hTΦ, U := U, hoU := hoU, hUconn := hUconn,
    hUcompact := hUcompact, hUfront := hUfront, hUint := hUint, hUchar := hUchar,
    hUoff := hUoff, hUbounded := hUbounded, hUcomponent := hUcomponent,
    S := S, hSdef := hSdef, hoS := hoS, hS := hS, hfS := hfS,
    B := B₀, hBopen := hBopen, hBsphere := hBsphere, hBclock := hBclock,
    H := H₀, hHvalue := hHvalue, hHopen := hHopen, hHsphere := hHsphere, hHclock := hHclock, hpole := hpole }
  obtain ⟨M,hM,A,store,hStoreInj,root,hRoot,waiting,done,hInitQueue,hInitDone,hEmpty,hInv,hLength,hOccurs,hSteps⟩ :=
    exists_indexed_partition_history P hc0 hstar T F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch D₀
  refine ⟨M,hM,A,root,(fun i => (store i).n),(fun i => (store i).hn),
    (fun i => (store i).d),(fun i => (store i).Φ),(fun i => (store i).c),
    (fun i => (store i).U),(fun i => (store i).S),(fun i => (store i).B),(fun i => (store i).H),
    ?_,?_,?_,waiting,done,⟨hInitQueue,hInitDone,hEmpty⟩,?_,?_,?_,?_⟩
  · change (store root).n = n ∧ HEq (store root).d d ∧ HEq (store root).Φ Φ ∧
      HEq (store root).c c ∧ (store root).U = U ∧ (store root).S = S ∧
      HEq (store root).B B₀ ∧ HEq (store root).H H₀
    rw [hRoot]
    exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩
  · intro i
    let Q := store i
    exact ⟨Q.hhead,Q.hinj,Q.hΦ,Q.hmark,Q.hc,Q.hseg,Q.hTΦ,Q.hoU,Q.hUconn,Q.hUcompact,
      Q.hUfront,Q.hUint,Q.hUchar,Q.hUoff,Q.hUbounded,Q.hUcomponent,Q.hSdef,Q.hoS,Q.hS,Q.hfS,
      Q.hBopen,Q.hBsphere,Q.hBclock,Q.hHvalue,Q.hHopen,Q.hHsphere,Q.hHclock,Q.hpole⟩
  · intro i
    obtain ⟨t,hi⟩ := hOccurs i
    have hSub := (hInv t).waiting_sub (store i) hi
    exact ⟨hSub,closure_mono hSub⟩
  · intro t
    let hI := hInv t
    refine ⟨hLength t,hI.done_nodup,?_,hI.done_sub,?_,?_,?_,?_,?_,?_⟩
    · have hPair : (waiting t).Pairwise (fun i j => Disjoint (store i).S (store j).S) :=
        (List.pairwise_map (f := store) (R := fun Q R : WaitingDisk P T => Disjoint Q.S R.S)).mp hI.waiting_pair
      exact List.pairwise_map.mpr hPair
    · intro x hx i hi
      exact hI.separate x hx (store i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    · intro z
      constructor
      · intro hz
        rcases (hI.closed_cover z).mp hz with hDone | ⟨Q,hQ,hzQ⟩
        · exact Or.inl hDone
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hQ
          exact Or.inr ⟨i,hi,hzQ⟩
      · rintro (hDone | ⟨i,hi,hz⟩)
        · exact (hI.closed_cover z).mpr (Or.inl hDone)
        · exact (hI.closed_cover z).mpr (Or.inr ⟨store i,List.mem_map.mpr ⟨i,hi,rfl⟩,hz⟩)
    · intro z
      constructor
      · intro hz
        rcases (hI.open_cover z).mp hz with hDone | ⟨Q,hQ,hzQ,hzt⟩
        · exact Or.inl hDone
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hQ
          exact Or.inr ⟨i,hi,hzQ,hzt⟩
      · rintro (hDone | ⟨i,hi,hz,hzt⟩)
        · exact (hI.open_cover z).mpr (Or.inl hDone)
        · exact (hI.open_cover z).mpr (Or.inr ⟨store i,List.mem_map.mpr ⟨i,hi,rfl⟩,hz,hzt⟩)
    · intro z
      constructor
      · rintro ⟨i,hi,hz⟩
        exact (hI.waiting_cover z).mp ⟨store i,List.mem_map.mpr ⟨i,hi,rfl⟩,hz⟩
      · intro hz
        obtain ⟨Q,hQ,hzQ⟩ := (hI.waiting_cover z).mpr hz
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hQ
        exact ⟨i,hi,hzQ⟩
    · intro i hi z hz
      exact waiting_component_after_processed P T S ⟨done t,(waiting t).map store⟩ hI
        (store i) (List.mem_map.mpr ⟨i,hi,rfl⟩) z hz
    · intro w hOld i hi
      exact waiting_boundary_of_exposed P T D₀ ⟨done t,(waiting t).map store⟩ hI w hOld
        (store i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · intro i
    obtain ⟨t,hi⟩ := hOccurs i
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp hi
    exact ⟨t,hStoreInj hji ▸ hj⟩
  · intro x
    have hEmptyRaw : ((waiting (Fin.last M)).map store) = [] := by rw [hEmpty]; rfl
    exact terminal_actual_face_cover P T S ⟨done (Fin.last M),(waiting (Fin.last M)).map store⟩
      (hInv _) hEmptyRaw x
  · intro t
    obtain ⟨current,rest,hCurrent,E,children,hStoreChildren,hNext,hDone⟩ := hSteps t
    refine ⟨current,(store current).hn,rest,hCurrent,E.x,⟨E.hx,E.hCsub,E.hClCsub,E.he0⟩,
      E.u,E.hu,E.p,⟨E.hp,E.hsecond,E.hthree,E.hbound,E.hcard⟩,E.hL,E.v,
      ⟨E.hget,E.hinj,E.hrange,E.hproj,E.hstep,E.hlookup⟩,
      E.f,⟨E.hends,E.hfhead,E.hfirst⟩,E.F,⟨E.hF,E.hmark,E.hfront,E.hvertex⟩,
      E.hthree,E.q,E.hq,E.hqbounds,E.s,E.old,⟨E.hs,E.hv,E.hs0,E.hs1,E.hv0,E.hv1⟩,
      E.hmatch,E.hcoverFace,E.hcoverParent,E.hsc,E.hvc,E.hdiagram,
      E.k,E.ends,(fun i => (E.gap i).n),(fun i => (E.gap i).hn),
      (fun i => (E.gap i).d),(fun i => (E.gap i).Φ),(fun i => (E.gap i).c),
      (fun i => (E.gap i).U),(fun i => (E.gap i).S),(fun i => (E.gap i).B),(fun i => (E.gap i).H),
      E.r,E.l,E.a,?_,?_,E.hentries,E.hwords,?_,E.hsub,E.hdis,E.hcover,E.hcomponent,E.hclosed,
      children,?_,hNext,hDone,?_⟩
    · intro i
      let Q := E.gap i
      exact ⟨Q.hhead,Q.hinj,Q.hΦ,Q.hmark,Q.hc,Q.hseg,Q.hTΦ,Q.hoU,Q.hUconn,Q.hUcompact,
        Q.hUfront,Q.hUint,Q.hUchar,Q.hUoff,Q.hUbounded,Q.hUcomponent,Q.hSdef,Q.hoS,Q.hS,Q.hfS,
        Q.hBopen,Q.hBsphere,Q.hBclock,Q.hHvalue,Q.hHopen,Q.hHsphere,Q.hHclock,Q.hpole⟩
    · intro i
      exact ⟨E.hl i,E.hlL i,E.hr i,E.hlen i,E.ha i,E.hformula i,E.harcFront i,E.hinter i,
        E.hgapAvoid i,E.hgapClosedAvoid i,E.hword i⟩
    · intro η
      have h := (congrArg (List.map (List.map η)) E.hwords).trans
        (Census.gapBoundaryWords_map_nat η (store current).word
          (List.ofFn (fun j => (E.f j).fst) ++ [((store current).d ⟨0,(store current).pos⟩).fst]) _)
      simpa only [WaitingDisk.word,List.map_ofFn,Function.comp_def] using h
    · intro i
      change (store (children i)).n = (E.gap i).n ∧ HEq (store (children i)).d (E.gap i).d ∧
        HEq (store (children i)).Φ (E.gap i).Φ ∧ HEq (store (children i)).c (E.gap i).c ∧
        (store (children i)).U = (E.gap i).U ∧ (store (children i)).S = (E.gap i).S ∧
        HEq (store (children i)).B (E.gap i).B ∧ HEq (store (children i)).H (E.gap i).H
      rw [hStoreChildren]
      exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩

    · intro η
      let word (i : Fin A) := List.ofFn (fun j => η ((store i).d j).fst)
      have hChildrenNamed : (List.ofFn children).map word =
          List.ofFn (fun i => List.ofFn (fun j => η ((E.gap i).d j).fst)) := by
        rw [List.map_ofFn]
        apply congrArg List.ofFn
        funext i
        dsimp only [Function.comp_def,word]
        rw [hStoreChildren]
      change (waiting t.succ).map word = _
      rw [hNext,List.map_append,hChildrenNamed]
      exact congrArg (fun xs => xs++rest.map word) (E.named_words η)

theorem exists_global_contact_peeling {N n : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 3 ≤ n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ))
    (U : Set ℂ) (hUoff : U ⊆ (Set.range c)ᶜ) (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U)
    (S : Set (UnitSphere (Space 3))) (hSdef : S = T ⁻¹' ((↑) '' U))
    (hoS : IsOpen S) (hS : IsConnected S) (hfS : frontier S = Set.range Φ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
 :
    ∃ M : ℕ, (0 < M ∧ M ≤ (Set.range (contactFace P)).ncard) ∧
    ∃ A : ℕ, ∃ root : Fin A,
    ∃ dn : Fin A → ℕ, ∃ hdn : ∀ i, 3 ≤ dn i,
    ∃ dd : ∀ i, Fin (dn i) → ContactDart P,
    ∃ dPhi : ∀ i, AddCircle (dn i : ℝ) → UnitSphere (Space 3),
    ∃ dc : ∀ i, AddCircle (dn i : ℝ) → ℂ,
    ∃ dU : Fin A → Set ℂ, ∃ dS : Fin A → Set (UnitSphere (Space 3)),
    ∃ dB : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (dU i),
    ∃ dH : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (dS i),
      (dn root = n ∧ HEq (dd root) d ∧ HEq (dPhi root) Φ ∧ HEq (dc root) c ∧ dU root = U ∧ dS root = S) ∧
      (∀ i,
        (∀ j, (dd i j).snd = (dd i (finRotate (dn i) j)).fst) ∧
        Function.Injective (fun j => (dd i j).fst) ∧
        Topology.IsClosedEmbedding (dPhi i) ∧
        (∀ j t, dPhi i (cyclicIntervalPoint j t) = contactArcParam P (dd i j) t) ∧
        Topology.IsClosedEmbedding (dc i) ∧
        (∀ j, Set.range (fun t : unitInterval => dc i (cyclicIntervalPoint j t)) =
          segment ℝ (dc i (cyclicIntervalPoint j 0)) (dc i (cyclicIntervalPoint (finRotate (dn i) j) 0))) ∧
        (∀ y, T (dPhi i y) = (dc i y : OnePoint ℂ)) ∧
        IsOpen (dU i) ∧ IsConnected (dU i) ∧ IsCompact (closure (dU i)) ∧
        frontier (dU i) = Set.range (dc i) ∧ interior (closure (dU i)) = dU i ∧
        (∀ y, y ∉ Set.range (dc i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (dc i))ᶜ y) ↔ y ∈ dU i)) ∧
        dU i ⊆ (Set.range (dc i))ᶜ ∧ Bornology.IsBounded (dU i) ∧
        (∀ y ∈ dU i, connectedComponentIn (Set.range (dc i))ᶜ y = dU i) ∧
        dS i = T ⁻¹' ((↑) '' dU i) ∧ IsOpen (dS i) ∧ IsConnected (dS i) ∧ frontier (dS i) = Set.range (dPhi i) ∧
        dB i '' {z | ‖z.val‖ < 1} = {z : closure (dU i) | z.val ∈ dU i} ∧
        dB i '' {z | ‖z.val‖ = 1} = {z : closure (dU i) | z.val ∈ Set.range (dc i)} ∧
        (∀ y, (dB i (standardDiskBoundaryPoint (dn i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hdn i; omega : 0 < dn i))) y)).val = dc i y) ∧
        (∀ z, (dH i z).val = T.symm ((dB i z).val : OnePoint ℂ)) ∧
        dH i '' {z | ‖z.val‖ < 1} = {z : closure (dS i) | z.val ∈ dS i} ∧
        dH i '' {z | ‖z.val‖ = 1} = {z : closure (dS i) | z.val ∈ Set.range (dPhi i)} ∧
        (∀ y, (dH i (standardDiskBoundaryPoint (dn i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hdn i; omega : 0 < dn i))) y)).val = dPhi i y) ∧
        T.symm ∞ ∉ closure (dS i)) ∧
      (∀ i, dS i ⊆ S ∧ closure (dS i) ⊆ closure S) ∧
    ∃ waiting : Fin (M+1) → List (Fin A),
    ∃ done : Fin (M+1) → List (ContactFaceBase P),
      (waiting 0 = [root] ∧ done 0 = [] ∧ waiting (Fin.last M) = []) ∧
      (∀ t,
        (done t).length = t.val ∧ (done t |>.map (contactFace P)).Nodup ∧
        (waiting t |>.map dS).Pairwise Disjoint ∧
        (∀ x ∈ done t, contactFace P x ⊆ S) ∧
        (∀ x ∈ done t, ∀ i ∈ waiting t, Disjoint (contactFace P x) (dS i)) ∧
        (∀ z, z ∈ closure S ↔
          (∃ x ∈ done t, z ∈ closure (contactFace P x)) ∨ ∃ i ∈ waiting t, z ∈ closure (dS i)) ∧
        (∀ z, (z ∈ S ∧ z ∉ sphereContactTrace P) ↔
          (∃ x ∈ done t, z ∈ contactFace P x) ∨ ∃ i ∈ waiting t, z ∈ dS i ∧ z ∉ sphereContactTrace P) ∧
        (∀ z, (∃ i ∈ waiting t, z ∈ dS i) ↔ z ∈ S ∧ ∀ x ∈ done t, z ∉ closure (contactFace P x)) ∧
        (∀ i ∈ waiting t, ∀ z ∈ dS i,
          connectedComponentIn (S \ ⋃ x ∈ done t, closure (contactFace P x)) z = dS i) ∧
        ∀ w : LiftedVertex N,
          (w ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ done t, w ∈ contactFaceVertices P x) →
          ∀ i ∈ waiting t, liftedSpherePoint P w ∈ closure (dS i) ↔
            w ∈ Set.range (fun j => (dd i j).fst)) ∧
      (∀ i, ∃ t, i ∈ waiting t) ∧
      (∀ x : ContactFaceBase P, x.val ∈ S ↔ ∃ y ∈ done (Fin.last M), contactFace P y = contactFace P x) ∧
      ∀ t : Fin M, ∃ current : Fin A, ∃ hCurrent : 3 ≤ dn current, ∃ rest : List (Fin A),
        waiting t.castSucc = current::rest ∧
    ∃ x : ContactFaceBase P,
    (x.val ∈ (dS current) ∧
    contactFace P x ⊆ (dS current) ∧
    closure (contactFace P x) ⊆ closure (dS current) ∧
    sphereContactArc P ((dd current) (⟨0,by omega⟩ : Fin (dn current))) ⊆ frontier (contactFace P x)) ∧
    ∃ u : contactFaceVertices P x,
    u.val = ((dd current) (⟨0,by omega⟩ : Fin (dn current))).fst ∧
    ∃ p : (contactFaceBoundaryGraph P x).Walk u u,
    (p.IsCycle ∧
    p.snd.val = ((dd current) (⟨0,by omega⟩ : Fin (dn current))).snd ∧
    3 ≤ p.length ∧
    p.length ≤ N ∧
    p.length = (contactFaceVertices P x).ncard) ∧
    ∃ hL : 0 < p.length,
    ∃ v : Fin p.length → LiftedVertex N,
    ((∀ i, v i = (p.getVert i.val).val) ∧
    Function.Injective v ∧
    Set.range v = contactFaceVertices P x ∧
    Function.Injective (fun i => (v i).1) ∧
    (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
    (∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
            (liftedContactGraph P.val).Adj a b ↔ ∃ i,
              (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a))) ∧
    ∃ f : Fin p.length → ContactDart P,
    ((∀ i, (f i).fst = v i ∧ (f i).snd = v (finRotate p.length i)) ∧
    (∀ i, (f i).snd = (f (finRotate p.length i)).fst) ∧
    f ⟨0,hL⟩ = ((dd current) (⟨0,by omega⟩ : Fin (dn current)))) ∧
    ∃ Fface : AddCircle (p.length : ℝ) → UnitSphere (Space 3),
    (Topology.IsClosedEmbedding Fface ∧
    (∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t) ∧
    Set.range Fface = frontier (contactFace P x) ∧
    (∀ i, Fface (cyclicIntervalPoint i 0) = liftedSpherePoint P (v i))) ∧
    (∃ hFaceLength : 3 ≤ p.length, ∃ q, ∃ hq : 2 ≤ q, (q ≤ p.length ∧ q ≤ (dn current)) ∧
    ∃ s : Fin q → Fin p.length, ∃ v : Fin q → Fin (dn current),
      (StrictMono s ∧ StrictMono v ∧
        s ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ s ⟨1,by omega⟩ = ⟨1,by omega⟩ ∧
        v ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ v ⟨1,by omega⟩ = ⟨1,by omega⟩) ∧
      (∀ i, Fface (cyclicIntervalPoint (s i) 0) = (dPhi current) (cyclicIntervalPoint (v i) 0)) ∧
      (∀ r : Fin p.length, Fface (cyclicIntervalPoint r 0) ∈ Set.range (dPhi current) ↔ ∃ i, s i = r) ∧
      (∀ j : Fin (dn current), (dPhi current) (cyclicIntervalPoint j 0) ∈ Set.range Fface ↔ ∃ i, v i = j) ∧
      StrictMono (Fin.snoc (fun i => (s i).val) p.length) ∧
      StrictMono (Fin.snoc (fun i => (v i).val) (dn current)) ∧
      (∀ i : Fin (q+1),
        Fface ((((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (p.length : ℝ)) =
        (dPhi current) ((((Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle ((dn current) : ℝ))) ∧
    let positions := List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (v j).val) (dn current) : Fin (q+1) → ℕ) i.succ))
    ∃ k : ℕ,
    ∃ ends : Fin k → ((ℕ × ℕ) × (ℕ × ℕ)),
    ∃ m : Fin k → ℕ, ∃ hm : ∀ i, 3 ≤ m i,
    ∃ dg : ∀ i, Fin (m i) → ContactDart P,
    ∃ Φg : ∀ i, AddCircle (m i : ℝ) → UnitSphere (Space 3),
    ∃ cg : ∀ i, AddCircle (m i : ℝ) → ℂ,
    ∃ Ug : Fin k → Set ℂ,
    ∃ G : Fin k → Set (UnitSphere (Space 3)),
    ∃ Bg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (Ug i),
    ∃ Hg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (G i),
    ∃ r : Fin k → Fin p.length, ∃ l : Fin k → ℕ,
    ∃ a : Fin k → unitInterval → UnitSphere (Space 3),
      (∀ i,
        (∀ j, (dg i j).snd = (dg i (finRotate (m i) j)).fst) ∧
        Function.Injective (fun j => (dg i j).fst) ∧
        Topology.IsClosedEmbedding (Φg i) ∧
        (∀ j t, Φg i (cyclicIntervalPoint j t) = contactArcParam P (dg i j) t) ∧
        Topology.IsClosedEmbedding (cg i) ∧
        (∀ j, Set.range (fun t : unitInterval => cg i (cyclicIntervalPoint j t)) =
          segment ℝ (cg i (cyclicIntervalPoint j 0)) (cg i (cyclicIntervalPoint (finRotate (m i) j) 0))) ∧
        (∀ y, T (Φg i y) = (cg i y : OnePoint ℂ)) ∧
        IsOpen (Ug i) ∧ IsConnected (Ug i) ∧ IsCompact (closure (Ug i)) ∧
        frontier (Ug i) = Set.range (cg i) ∧ interior (closure (Ug i)) = Ug i ∧
        (∀ y, y ∉ Set.range (cg i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (cg i))ᶜ y) ↔ y ∈ Ug i)) ∧
        Ug i ⊆ (Set.range (cg i))ᶜ ∧ Bornology.IsBounded (Ug i) ∧
        (∀ y ∈ Ug i, connectedComponentIn (Set.range (cg i))ᶜ y = Ug i) ∧
        G i = T ⁻¹' ((↑) '' Ug i) ∧ IsOpen (G i) ∧ IsConnected (G i) ∧ frontier (G i) = Set.range (Φg i) ∧
        Bg i '' {z | ‖z.val‖ < 1} = {z : closure (Ug i) | z.val ∈ Ug i} ∧
        Bg i '' {z | ‖z.val‖ = 1} = {z : closure (Ug i) | z.val ∈ Set.range (cg i)} ∧
        (∀ y, (Bg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = cg i y) ∧
        (∀ z, (Hg i z).val = T.symm ((Bg i z).val : OnePoint ℂ)) ∧
        Hg i '' {z | ‖z.val‖ < 1} = {z : closure (G i) | z.val ∈ G i} ∧
        Hg i '' {z | ‖z.val‖ = 1} = {z : closure (G i) | z.val ∈ Set.range (Φg i)} ∧
        (∀ y, (Hg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = Φg i y) ∧
        T.symm ∞ ∉ closure (G i)) ∧
      (∀ i,
        0 < l i ∧ l i < p.length ∧ (r i).val = (ends i).1.1 ∧ l i = (ends i).2.1-(ends i).1.1 ∧
        Topology.IsClosedEmbedding (a i) ∧
        (∀ t, a i t = cyclicPrefixArc Fface (l i) (r i) t) ∧
        Set.range (a i) ⊆ frontier (contactFace P x) ∧
        closure (G i) ∩ closure (contactFace P x) = Set.range (a i) ∧
        Disjoint (G i) (closure (contactFace P x)) ∧ Disjoint (closure (G i)) (contactFace P x) ∧
        List.ofFn (fun j => (dg i j).fst) = Census.gapBoundaryWord
          (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst])
          (ends i).1 (ends i).2) ∧
      List.ofFn ends = Census.gapBoundaryEntries
        (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]) positions ∧
      List.ofFn (fun i => List.ofFn (fun j => (dg i j).fst)) = Census.gapBoundaryWords
        (List.ofFn (fun j => ((dd current) j).fst)) (List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]) positions ∧
      (∀ η : LiftedVertex N → ℕ,
        List.ofFn (fun i => List.ofFn (fun j => η (dg i j).fst)) = Census.gapDisks
          ((List.ofFn (fun j => ((dd current) j).fst)).map η)
          ((List.ofFn (fun j => (f j).fst) ++ [((dd current) ⟨0,by omega⟩).fst]).map η) positions) ∧
      (∀ i, G i ⊆ (dS current) ∧ closure (G i) ⊆ closure (dS current)) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
      (∀ z, (∃ i, z ∈ G i) ↔ z ∈ (dS current) \ closure (contactFace P x)) ∧
      (∀ i, ∀ z ∈ G i, connectedComponentIn ((dS current) \ closure (contactFace P x)) z = G i) ∧
      (∀ z, z ∈ closure (dS current) ↔ z ∈ closure (contactFace P x) ∨ ∃ i, z ∈ closure (G i)) ∧
      ∃ children : Fin k → Fin A,
        (∀ i, dn (children i) = m i ∧ HEq (dd (children i)) (dg i) ∧
          HEq (dPhi (children i)) (Φg i) ∧ HEq (dc (children i)) (cg i) ∧
          dU (children i) = Ug i ∧ dS (children i) = G i ∧
          HEq (dB (children i)) (Bg i) ∧ HEq (dH (children i)) (Hg i)) ∧
        waiting t.succ = List.ofFn children++rest ∧ done t.succ = done t.castSucc++[x] ∧
        ∀ η : LiftedVertex N → ℕ,
          (waiting t.succ).map (fun i => List.ofFn (fun j => η (dd i j).fst)) =
            Census.gapDisks ((List.ofFn (fun j => (dd current j).fst)).map η)
              ((List.ofFn (fun j => (f j).fst) ++ [(dd current ⟨0,by omega⟩).fst]).map η) positions ++
              rest.map (fun i => List.ofFn (fun j => η (dd i j).fst))
    ) := by
  have hUne : U.Nonempty := by
    obtain ⟨z,hz⟩ := hS.nonempty
    have hzU : z ∈ T ⁻¹' ((↑) '' U) := hSdef ▸ hz
    obtain ⟨y,hy,_⟩ := hzU
    exact ⟨y,hy⟩
  obtain ⟨_hUdata,B₀,⟨hBopen,hBsphere,hBclock⟩,H₀,hHvalue,hHopen,hHsphere,hHclock,hpole⟩ :=
    exists_supplied_marked_region_disk_charts hn c hc hseg Φ T hTΦ U hUne hUoff hUbounded hUcomponent S hSdef
  obtain ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,hInit,hRest⟩ :=
    exists_global_contact_peeling_with_supplied_charts P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere hHclock hpole
  exact ⟨M,hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,dH,
    ⟨hInit.1,hInit.2.1,hInit.2.2.1,hInit.2.2.2.1,hInit.2.2.2.2.1,hInit.2.2.2.2.2.1⟩,hRest⟩

end LinePackings
