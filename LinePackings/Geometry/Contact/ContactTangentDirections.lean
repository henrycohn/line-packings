module

public import LinePackings.Geometry.Spherical.GnomonicDisplacement
public import LinePackings.Geometry.Contact.ContactTangents
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The complete finite tangent star in its actual vector plane

Outgoing darts and their normalized tangents are retained without a chosen
ordering. The literal family is empty at an isolated vertex. At a genuine
core vertex, strict stars produce both signs in every unit tangent direction
and at least three distinct rays.
-/

@[expose] public section

namespace LinePackings

variable {N : ℕ}

abbrev OutgoingContactDart (P : LinePacking 3 N) (u : LiftedVertex N) :=
  {e : ContactDart P // e.fst = u}

noncomputable def outgoingContactTangent (P : LinePacking 3 N) (u : LiftedVertex N)
    (e : OutgoingContactDart P u) : sphereTangentPlane (liftedSpherePoint P u) :=
  ⟨contactTangent P e.val,by
    apply (mem_sphereTangentPlane _ _).mpr
    change inner ℝ (liftedPoint P.val u) (contactTangent P e.val) = 0
    simpa only [e.property] using inner_contactTangent P e.val⟩

theorem outgoingContactTangent_val (P : LinePacking 3 N) (u : LiftedVertex N)
    (e : OutgoingContactDart P u) : (outgoingContactTangent P u e).val = contactTangent P e.val := rfl

theorem norm_outgoingContactTangent (P : LinePacking 3 N) (u : LiftedVertex N)
    (e : OutgoingContactDart P u) : ‖outgoingContactTangent P u e‖ = 1 :=
  norm_contactTangent P e.val

theorem outgoingContactTangent_injective (P : LinePacking 3 N) (u : LiftedVertex N) :
    Function.Injective (outgoingContactTangent P u) := by
  intro e f h
  apply Subtype.ext
  exact contactTangent_injective_at_vertex P (e.property.trans f.property.symm) (congrArg Subtype.val h)

noncomputable def contactTangentDirections (P : LinePacking 3 N) (u : LiftedVertex N) :
    Set (sphereTangentPlane (liftedSpherePoint P u)) := Set.range (outgoingContactTangent P u)

theorem contactTangentDirections_finite (P : LinePacking 3 N) (u : LiftedVertex N) :
    (contactTangentDirections P u).Finite := by
  classical
  exact Set.finite_range _

theorem norm_eq_one_of_mem_contactTangentDirections (P : LinePacking 3 N) (u : LiftedVertex N)
    {w : sphereTangentPlane (liftedSpherePoint P u)} (hw : w ∈ contactTangentDirections P u) : ‖w‖ = 1 := by
  obtain ⟨e,rfl⟩ := hw
  exact norm_outgoingContactTangent P u e

theorem contactTangentDirections_nonempty_iff (P : LinePacking 3 N) (u : LiftedVertex N) :
    (contactTangentDirections P u).Nonempty ↔ u ∈ (liftedContactGraph P.val).support := by
  constructor
  · rintro ⟨_,e,rfl⟩
    apply (SimpleGraph.mem_support _).mpr
    exact ⟨e.val.snd,by simpa only [e.property] using e.val.adj⟩
  · intro hu
    obtain ⟨v,hv⟩ := (SimpleGraph.mem_support _).mp hu
    let e : OutgoingContactDart P u := ⟨⟨(u,v),hv⟩,rfl⟩
    exact ⟨outgoingContactTangent P u e,e,rfl⟩

theorem contactTangentDirections_strict_star (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support)
    (w : sphereTangentPlane (liftedSpherePoint P u)) (hw : ‖w‖ = 1) :
    ∃ t ∈ contactTangentDirections P u, 0 < inner ℝ w t := by
  obtain ⟨v,hv⟩ := (SimpleGraph.mem_support _).mp hu
  let e : ContactDart P := ⟨(u,v),hv⟩
  have hperp : inner ℝ (liftedPoint P.val u) w.val = 0 :=
    (mem_sphereTangentPlane _ _).mp w.property
  obtain ⟨f,hf,hpos⟩ := contactTangent_strict_star P hc hstar e w.val hw hperp
  let f' : OutgoingContactDart P u := ⟨f,hf⟩
  exact ⟨outgoingContactTangent P u f',⟨f',rfl⟩,hpos⟩

theorem three_le_ncard_contactTangentDirections (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    3 ≤ (contactTangentDirections P u).ncard := by
  obtain ⟨t₀,ht₀⟩ := (contactTangentDirections_nonempty_iff P u).mpr hu
  obtain ⟨w,hw,hpw,htw⟩ := exists_unit_orthogonal_pair (liftedPoint P.val u) t₀.val
  let w' : sphereTangentPlane (liftedSpherePoint P u) := ⟨w,(mem_sphereTangentPlane _ _).mpr hpw⟩
  have hw' : ‖w'‖ = 1 := hw
  obtain ⟨t₁,ht₁,hpos⟩ := contactTangentDirections_strict_star P hc hstar u hu w' hw'
  obtain ⟨t₂,ht₂,hneg⟩ := contactTangentDirections_strict_star P hc hstar u hu (-w') (by simpa only [norm_neg] using hw')
  have hzero : inner ℝ w' t₀ = 0 := by
    change inner ℝ w t₀.val = 0
    rwa [real_inner_comm]
  have hneg' : inner ℝ w' t₂ < 0 := by
    rw [inner_neg_left] at hneg
    exact neg_pos.mp hneg
  have h01 : t₀ ≠ t₁ := by intro h; rw [← h,hzero] at hpos; exact lt_irrefl _ hpos
  have h02 : t₀ ≠ t₂ := by intro h; rw [← h,hzero] at hneg'; exact lt_irrefl _ hneg'
  have h12 : t₁ ≠ t₂ := by intro h; rw [h] at hpos; exact (not_lt_of_ge hneg'.le) hpos
  exact (Set.two_lt_ncard_iff (contactTangentDirections_finite P u)).mpr ⟨t₀,t₁,t₂,ht₀,ht₁,ht₂,h01,h02,h12⟩

theorem exists_sphereTangentPlane_complex_isometry (p : UnitSphere (Space 3)) :
    Nonempty (sphereTangentPlane p ≃ₗᵢ[ℝ] ℂ) := by
  let : Fact (Module.finrank ℝ (Space 3) = 2+1) := ⟨by simp [Space]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (E := Space 3) 2 (unitSphere_ne_zero p)
  change Nonempty ((ℝ ∙ p.val)ᗮ ≃ₗᵢ[ℝ] ℂ)
  exact ⟨(Complex.isometryOfOrthonormal b).symm⟩

theorem finrank_sphereTangentPlane (p : UnitSphere (Space 3)) :
    Module.finrank ℝ (sphereTangentPlane p) = 2 := by
  obtain ⟨U⟩ := exists_sphereTangentPlane_complex_isometry p
  exact U.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex

end LinePackings
