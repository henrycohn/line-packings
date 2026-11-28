module

public import LinePackings.Certificates.Geometry.StressDarts
public import LinePackings.Certificates.Geometry.StressFlexDimension
public import LinePackings.Certificates.Geometry.StressCone
public import LinePackings.Certificates.Geometry.StressOrientation
public import LinePackings.Certificates.Geometry.StressFourCycle
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A common flex for all positive stress supports

The supports of nonnegative equilibria are a finite family of contact
subsets. For each support the certificate bounds the dimension after
fixing the support. Allowing one common rotation there adds at most
three dimensions. A finite union of these proper subspaces cannot cover
the flex space of the active packing.
-/

@[expose] public section

namespace LinePackings.Certificates
open Census LinePackings.Certificates.Map

/-- A rotation with prescribed angular velocity, leaving the inactive
labels fixed as in the smaller contact-core calculation. -/
noncomputable def activeRotation {N : ℕ} (X : Configuration 3 N) (n : ℕ) :
    Space 3 →ₗ[ℝ] Configuration 3 N :=
  LinearMap.pi fun i => if i.val < n then angularVelocityAt (X i) else 0

theorem activeRotation_apply {N : ℕ} (X : Configuration 3 N) (n : ℕ) (a : Space 3) (i : Fin N) :
    activeRotation X n a i = if i.val < n then spaceCross a (X i) else 0 := by
  change (if i.val < n then angularVelocityAt (X i) else 0) a = _
  split <;> rfl

variable {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
variable (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
variable (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
variable (hc : 0 < coherence (s.inRotation w)) (hn : N ≤ 12)
variable (orient : ∀ i j k : Fin N, Nz t i.val j.val k.val →
  tripleDet (s.inRotation w i) (s.inRotation w j) (s.inRotation w k) ≠ 0)

include hm ht hc hn orient in
theorem stressSupport_rank_bound (hcert : Support t)
    (weights : (contactsAt (s.inRotation w) (coherence (s.inRotation w))) → ℝ)
    (hw : ∀ a, 0 ≤ weights a) (hp : ∃ a, 0 < weights a)
    (heq : weights ∈ equilibriumWeights (s.inRotation w)) :
    Fintype.card (contactsAt (s.inRotation w) (coherence (s.inRotation w))) + 3 +
      Module.finrank ℝ (pinnedFlex (s.inRotation w) t (stressDarts (s.inRotation w) weights)) ≤
      2*nv t := by
  obtain ⟨l,_,hall,_,hsupp⟩ := hcert
  have hs := stressDarts_closed s hm ht hc hn weights hw heq
  rcases hsupp _ hs (stressDarts_nonempty s hp) with hsingle | hpair | ⟨U,b,forest,cover,hdims⟩
  · exact False.elim (not_single_stressDarts s hm hc hn weights hw heq hsingle)
  · exact False.elim (not_pair_stressDarts s hm hc hn orient weights hw heq hpair)
  · have h₁ := finrank_pinnedFlex_le_roots hn s hm ht hc orient hs.1 forest cover
    have h₂ := twice_card_contacts_le_darts s hm ht hc hn (fun d => (hall d).mp)
    omega

include hm ht hc hn in
private theorem posStress_rank_bound (hcert : PosStress t)
    (weights : (contactsAt (s.inRotation w) (coherence (s.inRotation w))) → ℝ)
    (hw : ∀ a, 0 ≤ weights a) (hp : ∃ a, 0 < weights a)
    (heq : weights ∈ equilibriumWeights (s.inRotation w)) :
    Fintype.card (contactsAt (s.inRotation w) (coherence (s.inRotation w))) + 3 +
      Module.finrank ℝ (pinnedFlex (s.inRotation w) t (stressDarts (s.inRotation w) weights)) ≤
      2*nv t := by
  let X := s.inRotation w
  have hpos := positive_weights_of_posStress s hm ht hc hn hcert weights hw hp heq
  have hzero : pinnedFlex X t (stressDarts X weights) = ⊥ := by
    apply le_antisymm _ bot_le
    intro V hV
    change V = 0
    funext i
    by_cases hi : i.val < nv t
    · obtain ⟨j,hj⟩ := (s.rotation_active_iff hm i).mpr (ht.order ▸ hi)
      obtain ⟨p,_⟩ := IncidentContact.exists_of_adj (show (projectiveContactGraph X).Adj i j from hj)
      exact hV.2.2.2 _ ⟨i,p,rfl,hpos p.val⟩ i (contactDartCode_parts hn X i p.other).1.symm
    · exact hV.2.2.1 i (Nat.le_of_not_gt hi)
  obtain ⟨l,_,hall,hsparse,_⟩ := hcert
  have hcount := twice_card_contacts_le_darts s hm ht hc hn (fun d => (hall d).mp)
  change Fintype.card _ + 3 + Module.finrank ℝ (pinnedFlex X t (stressDarts X weights)) ≤ _
  rw [hzero,finrank_bot,add_zero]
  omega

include hm ht in
private theorem rotation_mem_activeFlex (axis : Space 3) :
    activeRotation (s.inRotation w) (nv t) axis ∈ pinnedFlex (s.inRotation w) t (fun _ => False) := by
  let X := s.inRotation w
  have active (i : Fin N) (h : (contactNeighbors X i).Nonempty) : i.val < nv t :=
    ht.order ▸ (s.rotation_active_iff hm i).mp h
  refine ⟨fun i => ?_,fun i j hij => ?_,fun i hi => ?_,by simp⟩
  · by_cases hi : i.val < nv t
    · rw [activeRotation_apply,ite_eq_left hi,inner_spaceCross_eq_tripleDet,tripleDet_self_left]
    · simp only [activeRotation_apply,ite_eq_right hi,inner_zero_right]
  · have hi := active i ⟨j,hij⟩
    have hj := active j ⟨i,hij.symm⟩
    simp only [activeRotation_apply,hi,hj,ite_true,inner_spaceCross_eq_tripleDet]
    rw [tripleDet_cyclic (X j) axis (X i),tripleDet_swap_left (X i) axis (X j),add_neg_cancel]
  · simp only [activeRotation_apply,ite_eq_right (Nat.not_lt.mpr hi)]

include hm ht hc hn in
/-- A single full-contact flex moves each possible stress support by more
than a rigid rotation. Only the table incidences, determinant signs and
the real packing enter this conclusion. -/
theorem exists_flex_moving_all_stress_supports
    (hcert : PosStress t ∨ (Support t ∧ ∀ i j k : Fin N, Nz t i.val j.val k.val →
      tripleDet (s.inRotation w i) (s.inRotation w j) (s.inRotation w k) ≠ 0)) :
    let X := s.inRotation w
    ∃ V : pinnedFlex X t (fun _ => False), ∀ weights ∈ equilibriumWeights X,
      (∀ a, 0 ≤ weights a) → (∃ a, 0 < weights a) →
      ¬ ∃ axis : Space 3, ∀ i, (∃ p : IncidentContact X i, 0 < weights p.val) →
          V.val i = spaceCross axis (X i) := by
  classical
  let X := s.inRotation w
  let E := ↥(contactsAt X (coherence X))
  let F := pinnedFlex X t (fun _ => False)
  let R := LinearMap.range (activeRotation X (nv t))
  let darts (A : Finset E) (d : ℕ) :=
    ∃ i : Fin N, ∃ p : IncidentContact X i, d = contactDartCode X i p.other ∧ p.val ∈ A
  have hsupp (a : E → ℝ) : darts (positiveWeightSupport a) = stressDarts X a := by
    funext d
    simp only [darts,stressDarts,mem_positiveWeightSupport]
  let I := {A : Finset E // ∃ a ∈ equilibriumWeights X, (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) ∧
      positiveWeightSupport a = A}
  let bad (A : I) : Submodule ℝ F := (pinnedFlex X t (darts A.val) ⊔ R).comap F.subtype
  have hdimR : Module.finrank ℝ R ≤ 3 := by
    simpa only [R,Space,finrank_euclideanSpace,Fintype.card_fin] using
      (activeRotation X (nv t)).finrank_range_le
  have facts := s.rotation_facts hm
  have hlarge := card_contacts_add_finrank_activeFlex (ht.order ▸ ht.fits) ⟨X,facts.1⟩ hc facts.2.2.2.2 rfl
  have hbad (A : I) : bad A ≠ ⊤ := by
    obtain ⟨a,ha,ha₀,ha₁,haS⟩ := A.property
    have hsize := hcert.elim (fun hp => posStress_rank_bound s hm ht hc hn hp a ha₀ ha₁ ha)
      (fun hs => stressSupport_rank_bound s hm ht hc hn hs.2 hs.1 a ha₀ ha₁ ha)
    have hS : darts A.val = stressDarts X a := by rw [← haS,hsupp]
    let Z := pinnedFlex X t (darts A.val)
    have hdimZ : Fintype.card E + 3 + Module.finrank ℝ Z ≤ 2*nv t := by
      change Fintype.card E + 3 + Module.finrank ℝ (pinnedFlex X t (darts A.val)) ≤ _
      rw [hS]; exact hsize
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Z R
    have hlt : Module.finrank ℝ ↥(Z ⊔ R : Submodule ℝ (Configuration 3 N)) < Module.finrank ℝ F := by
      change 2*nv t < Fintype.card E + Module.finrank ℝ F at hlarge
      omega
    intro he
    have hle : F ≤ Z ⊔ R := by
      intro u hu
      have h : (⟨u,hu⟩ : F) ∈ bad A := he ▸ Submodule.mem_top
      exact h
    exact hlt.not_ge (Submodule.finrank_mono hle)
  obtain ⟨V,hV⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨V,?_⟩
  intro a ha ha₀ ha₁
  rintro ⟨axis,haxis⟩
  let A : I := ⟨positiveWeightSupport a,a,ha,ha₀,ha₁,rfl⟩
  apply hV A
  let rot := activeRotation X (nv t) axis
  have hrot : rot ∈ F := rotation_mem_activeFlex s hm ht axis
  have hdiff := F.sub_mem V.property hrot
  have hpin : V.val - rot ∈ pinnedFlex X t (darts A.val) := by
    refine ⟨hdiff.1,hdiff.2.1,hdiff.2.2.1,?_⟩
    intro d hd i hi
    have hd' : stressDarts X a d := hsupp a ▸ hd
    have active := (stressDarts_closed s hm ht hc hn a ha₀ ha).1 d hd'
    have hlt : i.val < nv t := hi ▸ (ht.ends d active).1
    change V.val i - activeRotation X (nv t) axis i = 0
    rw [activeRotation_apply,ite_eq_left hlt,haxis i ((exists_stressDart_at_iff hn X a i).mp ⟨d,hd',hi.symm⟩),sub_self]
  exact Submodule.mem_sup.mpr ⟨_,hpin,rot,⟨axis,rfl⟩,sub_add_cancel _ _⟩

include hm ht hc hn in
/-- At a hypothetical selected minimum satisfying a sparse-map certificate,
some minimal nonnegative stress has a nonnegative second variation on a
flex whose restriction to the stress support is not a rotation. This is
the precise input to the positive spherical stress inequality. -/
theorem exists_minimal_stress_counterexample
    (hcert : PosStress t ∨ (Support t ∧ ∀ i j k : Fin N, Nz t i.val j.val k.val →
      tripleDet (s.inRotation w i) (s.inRotation w j) (s.inRotation w k) ≠ 0)) :
    let X := s.inRotation w
    ∃ V : pinnedFlex X t (fun _ => False), ∃ weights ∈ equilibriumWeights X,
      (∀ p, 0 ≤ weights p) ∧ (∃ p, 0 < weights p) ∧ MinimalPositiveSupport (equilibriumWeights X) weights ∧
      (¬ ∃ axis : Space 3, ∀ i, (∃ p : IncidentContact X i, 0 < weights p.val) →
        V.val i = spaceCross axis (X i)) ∧
      0 ≤ ∑ p, weights p * secondContactTerm X V.val p.val := by
  classical
  let X := s.inRotation w
  obtain ⟨V,hmoves⟩ := exists_flex_moving_all_stress_supports s hm ht hc hn hcert
  have facts := s.rotation_facts hm
  refine ⟨V,?_⟩
  by_contra hn
  apply not_isLocalMinOn_of_minimal_stress_variations facts.1.1 hc V.val V.property.1 _ _ facts.2.2.2.2
  · intro i j hij he
    have h := V.property.2.1 i j ((projectiveContactGraph_adj_iff ..).mpr ⟨hij.symm,he⟩)
    change inner ℝ (X i) (V.val j) + inner ℝ (X j) (V.val i) = 0 at h
    change inner ℝ (V.val i) (X j) + inner ℝ (X i) (V.val j) = 0
    have hs : inner ℝ (V.val i) (X j) = inner ℝ (X j) (V.val i) := real_inner_comm _ _
    rw [hs,add_comm]; exact h
  · intro a ha ha₀ ha₁ hm
    exact lt_of_not_ge fun h => hn ⟨a,ha,ha₀,ha₁,hm,hmoves a ha ha₀ ha₁,h⟩

end LinePackings.Certificates
