module

public import LinePackings.Certificates.Geometry.StressForest
public import LinePackings.Geometry.Contact.ContactStressNecessity
import LinePackings.Geometry.Contact.ContactTangentDirections
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Dimension of the flexes of the active contact core

Restrict velocities to the two-dimensional tangent plane at each active
vertex. A normalized equilibrium supplies a nonzero relation between
the contact derivatives, lowering their rank by at least one.
-/

public section
namespace LinePackings.Certificates

private theorem dimension_of_dependent_rows {E V : Type*} [Fintype E]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (R : V →ₗ[ℝ] (E → ℝ)) (a : E → ℝ) (hsum : ∑ p, a p = 1)
    (h : ∀ u, ∑ p, a p * R u p = 0) :
    Module.finrank ℝ V < Fintype.card E + Module.finrank ℝ (LinearMap.ker R) := by
  let L : (E → ℝ) →ₗ[ℝ] ℝ := ∑ p, a p • LinearMap.proj p
  have hL (b : E → ℝ) : L b = ∑ p, a p*b p := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
  have hLone : L 1 = 1 := by simpa only [hL,Pi.one_apply,mul_one] using hsum
  have hpos : 0 < Module.finrank ℝ (LinearMap.range L) :=
    Module.finrank_pos_iff.mpr ⟨⟨1,⟨1,hLone⟩⟩,0,ne_of_apply_ne Subtype.val one_ne_zero⟩
  have hle : LinearMap.range R ≤ LinearMap.ker L := by
    rintro y ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr ((hL _).trans (h v))
  have h₁ := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₁
  have h₂ := R.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono hle
  omega

private noncomputable abbrev CoreTangent {N n : ℕ} (hn : n ≤ N) (P : LinePacking 3 N) (i : Fin n) :=
  sphereTangentPlane (liftedSpherePoint P (⟨i.val,i.isLt.trans_le hn⟩,false))

private theorem core_tangent_dimension {N n : ℕ} (hn : n ≤ N) (P : LinePacking 3 N) :
    Module.finrank ℝ ((i : Fin n) → CoreTangent hn P i) = 2*n := by
  rw [Module.finrank_pi_fintype]
  simp only [CoreTangent,finrank_sphereTangentPlane,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  exact Nat.mul_comm ..

private noncomputable def liftCore {N n : ℕ} (hn : n ≤ N) (P : LinePacking 3 N) :
    ((i : Fin n) → CoreTangent hn P i) →ₗ[ℝ] Configuration 3 N where
  toFun u i := if h : i.val < n then (u ⟨i.val,h⟩).val else 0
  map_add' u v := by
    funext i
    by_cases hi : i.val < n <;> simp [hi]
  map_smul' r u := by
    funext i
    by_cases hi : i.val < n <;> simp [hi]

private theorem liftCore_at {N n : ℕ} {hn : n ≤ N} {P : LinePacking 3 N}
    (u : (i : Fin n) → CoreTangent hn P i) (i : Fin n) :
    liftCore hn P u ⟨i.val,i.isLt.trans_le hn⟩ = (u i).val := by
  change (if h : i.val < n then (u ⟨i.val,h⟩).val else 0) = _
  rw [dite_eq_left i.isLt]

private theorem liftCore_out {N n : ℕ} {hn : n ≤ N} {P : LinePacking 3 N}
    (u : (i : Fin n) → CoreTangent hn P i) (i : Fin N) (hi : n ≤ i.val) :
    liftCore hn P u i = 0 := by
  change (if h : i.val < n then (u ⟨i.val,h⟩).val else 0) = _
  rw [dite_eq_right hi.not_gt]

private theorem liftCore_tangent {N n : ℕ} {hn : n ≤ N} {P : LinePacking 3 N}
    (u : (i : Fin n) → CoreTangent hn P i) (i : Fin N) :
    inner ℝ (P.val i) (liftCore hn P u i) = 0 := by
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val,hi⟩
    change inner ℝ (P.val i) (liftCore hn P u ⟨j.val,j.isLt.trans_le hn⟩) = 0
    rw [liftCore_at]
    exact (mem_sphereTangentPlane _ _).mp (u j).property
  · rw [liftCore_out u i (Nat.le_of_not_gt hi),inner_zero_right]

private noncomputable def contactRows {N : ℕ} (X : Configuration 3 N) :
    Configuration 3 N →ₗ[ℝ] ((contactsAt X (coherence X)) → ℝ) :=
  LinearMap.pi fun p => ∑ i, (innerₗ (Space 3) (contactPairGradient X p.val i)).comp (LinearMap.proj i)

private theorem contactRows_apply {N : ℕ} (X V : Configuration 3 N) (p : contactsAt X (coherence X)) :
    contactRows X V p = ∑ i, inner ℝ (contactPairGradient X p.val i) (V i) := by
  simp only [contactRows,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,innerₗ_apply_apply]

private theorem equilibrium_annihilates_rows {N : ℕ} (X V : Configuration 3 N)
    (w : (contactsAt X (coherence X)) → ℝ)
    (h : ∀ i, ∑ p, w p • contactPairGradient X p.val i = 0) :
    ∑ p, w p * contactRows X V p = 0 := by
  simp only [contactRows_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp_rw [← real_inner_smul_left]
  rw [← sum_inner,h i,inner_zero_left]

private theorem flex_of_contactRows_zero {N : ℕ} {X V : Configuration 3 N}
    (hc : 0 < coherence X) (ht : ∀ i, inner ℝ (X i) (V i) = 0) (hz : contactRows X V = 0)
    (i j : Fin N) (h : (projectiveContactGraph X).Adj i j) :
    inner ℝ (X i) (V j) + inner ℝ (X j) (V i) = 0 := by
  have at_pair (p : contactsAt X (coherence X)) :
      inner ℝ (X p.val.val.1) (V p.val.val.2) + inner ℝ (X p.val.val.2) (V p.val.val.1) = 0 := by
    have he := gradient_inner_eq X V p.val
    simp only [ht,zero_smul,sub_zero] at he
    have hsum := congrFun hz p
    rw [contactRows_apply] at hsum
    have hzero : inner ℝ (WithLp.toLp 2 V) (WithLp.toLp 2 (contactPairGradient X p.val)) = 0 := by
      rw [PiLp.inner_apply]
      exact (Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)).trans hsum
    rw [he] at hzero
    have hne : inner ℝ (X p.val.val.1) (X p.val.val.2) ≠ 0 := fun h₀ =>
      hc.ne' (by rw [← mem_contactsAt.mp p.property,h₀,abs_zero])
    have h' := (mul_eq_zero.mp hzero).resolve_left hne
    have hswap : inner ℝ (X p.val.val.2) (V p.val.val.1) = inner ℝ (V p.val.val.1) (X p.val.val.2) := real_inner_comm _ _
    rw [hswap,add_comm]
    exact h'
  obtain ⟨hji,habs⟩ := (projectiveContactGraph_adj_iff ..).mp h
  rcases lt_or_gt_of_ne hji.symm with hij | hij
  · exact at_pair ⟨⟨(i,j),hij⟩,mem_contactsAt.mpr habs⟩
  · have he : |inner ℝ (X j) (X i)| = coherence X := (congrArg abs (real_inner_comm _ _)).trans habs
    exact (add_comm ..).trans (at_pair ⟨⟨(j,i),hij⟩,mem_contactsAt.mpr he⟩)

/-- The strict flex-dimension inequality used by the forest certificate,
on the original packing with the velocities of the last labels set to zero. -/
theorem card_contacts_add_finrank_activeFlex {N n : ℕ} (hn : n ≤ N) (P : LinePacking 3 N)
    (hc : 0 < coherence P.val)
    (hmin : IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} P.val)
    {t : ℕ} (horder : LinePackings.Certificates.Map.nv t = n) :
    2*n < Fintype.card (contactsAt P.val (coherence P.val)) +
      Module.finrank ℝ (pinnedFlex P.val t (fun _ => False)) := by
  classical
  let R := (contactRows P.val).comp (liftCore hn P)
  let F := pinnedFlex P.val t (fun _ => False)
  have hmem (u : LinearMap.ker R) : liftCore hn P u.val ∈ F :=
    ⟨liftCore_tangent _, flex_of_contactRows_zero hc (liftCore_tangent _) (LinearMap.mem_ker.mp u.property),
      fun i hi => liftCore_out _ i (horder ▸ hi), by simp⟩
  let J : LinearMap.ker R →ₗ[ℝ] F := ((liftCore hn P).comp (LinearMap.ker R).subtype).codRestrict F hmem
  have hJ : Function.Injective J := by
    intro u v h
    apply Subtype.ext
    funext i
    exact Subtype.ext ((liftCore_at u.val i).symm.trans
      ((congrArg (fun f : F => f.val ⟨i.val,i.isLt.trans_le hn⟩) h).trans (liftCore_at v.val i)))
  obtain ⟨w,_,hsum,hbalance⟩ := exists_contact_equilibrium_weights P.property.1 hc hmin
  have hdim := dimension_of_dependent_rows R w hsum (fun u => equilibrium_annihilates_rows P.val _ w hbalance)
  rw [core_tangent_dimension] at hdim
  exact hdim.trans_le (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hJ) _)

end LinePackings.Certificates
