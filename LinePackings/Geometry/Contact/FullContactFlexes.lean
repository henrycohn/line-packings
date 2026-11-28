module

public import LinePackings.Geometry.Contact.ContactLinearFlexes
public import LinePackings.Geometry.Contact.ContactStressMatrix
public import LinePackings.Geometry.Contact.ContactTangentDirections
public import LinePackings.Optimality.StressFlexes
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A common nonrotational flex for a sparse full contact set -/

public section

namespace LinePackings

private theorem exists_contact_flex_with_three_gauges {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (seed : Fin 3 → Fin N)
    (hsize : Fintype.card (contactsAt P.val (coherence P.val)) + 3 ≤ 2*N)
    (hmin : IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} P.val) :
    ∃ V : Configuration 3 N, V ≠ 0 ∧ (∀ i, inner ℝ (P.val i) (V i) = 0) ∧
      (∀ i j, i ≠ j → |inner ℝ (P.val i) (P.val j)| = coherence P.val →
        inner ℝ (V i) (P.val j)+inner ℝ (P.val i) (V j) = 0) ∧
      (∀ i j : Fin 3, i < j → inner ℝ (P.val (seed j)) (V (seed i)) = 0) := by
  classical
  let X := P.val
  let Contacts := ↥(contactsAt X (coherence X))
  let T (i : Fin N) := sphereTangentPlane (liftedSpherePoint P (i,false))
  let Vel := ∀ i : Fin N, T i
  let lift : Vel →ₗ[ℝ] Configuration 3 N := LinearMap.pi (fun i => (T i).subtype.comp (LinearMap.proj i))
  have hLift (V : Vel) (i : Fin N) : lift V i = (V i).val := rfl
  have htan (V : Vel) (i : Fin N) : inner ℝ (X i) (lift V i) = 0 :=
    (mem_sphereTangentPlane _ _).mp (V i).property
  let grad (p : Contacts) := contactPairGradient X p.val
  let R : Vel →ₗ[ℝ] (Contacts → ℝ) := (LinearMap.pi (fun p =>
    ∑ i, (innerₗ (Space 3) (grad p i)).comp (LinearMap.proj i))).comp lift
  have hR (V : Vel) (p : Contacts) : R V p = ∑ i, inner ℝ (grad p i) (lift V i) := by
    simp only [R,LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply,
      innerₗ_apply_apply]
  obtain ⟨w,_,hw,heq⟩ := exists_contact_equilibrium_weights P.property.1 hc hmin
  let L : (Contacts → ℝ) →ₗ[ℝ] ℝ := ∑ p, w p • LinearMap.proj p
  have hL (v : Contacts → ℝ) : L v = ∑ p, w p*v p := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
  have hker : LinearMap.range R ≤ LinearMap.ker L := by
    rintro y ⟨V,rfl⟩
    apply LinearMap.mem_ker.mpr
    simp only [hL,hR,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner]
    change inner ℝ (∑ p, w p • contactPairGradient P.val p.val i) (lift V i) = 0
    rw [heq,inner_zero_left]
  have hLone : L 1 = 1 := by simpa only [hL,Pi.one_apply,mul_one] using hw
  have hLdim : 0 < Module.finrank ℝ (LinearMap.range L) :=
    Module.finrank_pos_iff.mpr ⟨⟨1,⟨1,hLone⟩⟩,0,ne_of_apply_ne Subtype.val one_ne_zero⟩
  have hrank : Module.finrank ℝ (LinearMap.range R) + 3 < 2*N := by
    have hdim := L.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hdim
    have hle := Submodule.finrank_mono hker
    change Fintype.card Contacts + 3 ≤ 2*N at hsize
    omega
  let left : Fin 3 → Fin 3 := ![0,0,1]
  let right : Fin 3 → Fin 3 := ![1,2,2]
  let gauge : Vel →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi (fun j =>
    (innerₗ (Space 3) (X (seed (right j)))).comp ((LinearMap.proj (seed (left j))).comp lift))
  have hdim : Module.finrank ℝ Vel = 2*N := by
    rw [Module.finrank_pi_fintype]
    simp only [T,finrank_sphereTangentPlane,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_comm]
    rfl
  obtain ⟨V,hV,hflex,hgauge⟩ := exists_nonzero_of_finrank_range_add_lt R gauge (by
    rw [hdim,Module.finrank_pi,Fintype.card_fin]
    exact hrank)
  have hcontact (p : Contacts) : inner ℝ (lift V p.val.val.1) (X p.val.val.2)+
      inner ℝ (X p.val.val.1) (lift V p.val.val.2) = 0 := by
    have hz : R V p = 0 := congrFun hflex p
    have hr : R V p = inner ℝ (WithLp.toLp 2 (lift V)) (WithLp.toLp 2 (grad p)) := by
      rw [hR,PiLp.inner_apply]
      exact Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
    have h := gradient_inner_eq X (lift V) p.val
    simp only [htan,zero_smul,sub_zero] at h
    rw [hr,h] at hz
    have hne : inner ℝ (X p.val.val.1) (X p.val.val.2) ≠ 0 := by
      intro he
      have habs := mem_contactsAt.mp p.property
      rw [he,abs_zero] at habs
      exact hc.ne' habs.symm
    exact (mul_eq_zero.mp hz).resolve_left hne
  refine ⟨lift V,?_,htan V,?_,?_⟩
  · intro he
    apply hV
    funext i
    exact Subtype.ext ((hLift V i).symm.trans (congrFun he i))
  · intro i j hne h
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hcontact ⟨⟨(i,j),hij⟩,mem_contactsAt.mpr h⟩
    · have h' := hcontact ⟨⟨(j,i),hji⟩,mem_contactsAt.mpr (by simpa only [real_inner_comm] using h)⟩
      rw [real_inner_comm (X i) (lift V j),real_inner_comm (lift V i) (X j)] at h'
      simpa only [X,add_comm] using h'
  · intro i j hij
    have hs : ∀ i j : Fin 3, i < j → ∃ k : Fin 3, left k = i ∧ right k = j := by
      dsimp only [left,right]
      decide +kernel
    obtain ⟨k,hl,hr⟩ := hs i j hij
    have h : inner ℝ (X (seed (right k))) (lift V (seed (left k))) = 0 := congrFun hgauge k
    rwa [hl,hr] at h

/-- A sparse full support is excluded when every nonzero nonnegative
equilibrium has a positive semidefinite matrix with the position kernel.
The affine alternative uses a single flex for all such equilibria. -/
theorem not_isLocalMinOn_of_posSemidef_stresses {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (hactive : ∀ i, (contactNeighbors P.val i).Nonempty)
    (seed : Fin 3 → Fin N) (hspan : Submodule.span ℝ (Set.range (P.val ∘ seed)) = ⊤)
    (hsize : Fintype.card (contactsAt P.val (coherence P.val)) + 3 ≤ 2*N)
    (hPSD : ∀ w : (contactsAt P.val (coherence P.val)) → ℝ, (∀ e, 0 ≤ w e) → (∃ e, 0 < w e) →
      (∀ i, ∑ e, w e • contactPairGradient P.val e.val i = 0) →
      (contactStressMatrix P.val w).PosSemidef ∧
        LinearMap.ker (contactStressMatrix P.val w).mulVecLin = LinearMap.range (positionColumnMap P.val)) :
    ¬ IsLocalMinOn coherence {X : Configuration 3 N | ∀ i, ‖X i‖ = 1} P.val := by
  intro hmin
  obtain ⟨V,hV,ht,hf,hg⟩ := exists_contact_flex_with_three_gauges P hc seed hsize hmin
  refine not_isLocalMinOn_coherence_of_stress_second_variation P.property.1 hc V ht hf ?_ hmin
  intro w hw hpos heq
  obtain ⟨hps,hk⟩ := hPSD w hw hpos heq
  apply weighted_secondContactTerm_lt_of_nonzero_stress_action P.val V w hps
  by_contra! hz
  apply hV
  apply contact_flex_eq_zero_of_position_columns hstar hactive seed hspan ht hf hg
  intro k
  rw [← hk]
  exact LinearMap.mem_ker.mpr (hz k)

end LinePackings
