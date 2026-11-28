module

public import LinePackings.Geometry.TangentTwoStepDeterminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Gram bounds from the two arcs across a complete contact star -/

public section

namespace LinePackings

private theorem cos_bounds_of_complementary_runs {α θ : ℝ} (hα : Real.pi/3 < α)
    (a b : ℕ) (ha : (a : ℝ)*α ≤ θ) (hb : (b : ℝ)*α ≤ 2*Real.pi-θ) :
    Real.cos θ ≤ Real.cos ((min a b : ℕ)*α) ∧
      (3 ≤ max a b → Real.cos ((max a b : ℕ)*α) ≤ Real.cos θ) := by
  let short := min θ (2*Real.pi-θ)
  let long := max θ (2*Real.pi-θ)
  have hα₀ : 0 ≤ α := by linarith only [Real.pi_pos,hα]
  have hshort : ((min a b : ℕ) : ℝ)*α ≤ short := le_min
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left a b) hα₀).trans ha)
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right a b) hα₀).trans hb)
  have hlong : ((max a b : ℕ) : ℝ)*α ≤ long := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact hb.trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact ha.trans (le_max_left _ _)
  have hsum : short+long = 2*Real.pi := by
    have h := min_add_max θ (2*Real.pi-θ)
    change short+long = _ at h
    linarith only [h]
  have hshortπ : short ≤ Real.pi := by
    rcases le_total θ Real.pi with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith only [h])
  have hcos : Real.cos short = Real.cos θ := by
    rcases le_total θ (2*Real.pi-θ) with h | h
    · change Real.cos (min θ (2*Real.pi-θ)) = _
      rw [min_eq_left h]
    · change Real.cos (min θ (2*Real.pi-θ)) = _
      rw [min_eq_right h,Real.cos_two_pi_sub]
  refine ⟨hcos ▸ Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg _) hα₀) hshortπ hshort,?_⟩
  intro hl
  have h₃ : (3 : ℝ) ≤ ((max a b : ℕ) : ℝ) := by exact_mod_cast hl
  have ht : Real.pi < ((max a b : ℕ) : ℝ)*α := by
    linarith only [hα,mul_le_mul_of_nonneg_right h₃ hα₀]
  have hθ : short ≤ 2*Real.pi-((max a b : ℕ) : ℝ)*α := by linarith only [hsum,hlong]
  have hnonneg : 0 ≤ short := (mul_nonneg (Nat.cast_nonneg _) hα₀).trans hshort
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hnonneg (by linarith only [ht]) hθ
  rwa [Real.cos_two_pi_sub,hcos] at h

theorem contact_neighbors_inner_eq_tangents {N : ℕ} (P : LinePacking 3 N) (u : LiftedVertex N)
    (e f : OutgoingContactDart P u) :
    inner ℝ (liftedPoint P.val e.val.snd) (liftedPoint P.val f.val.snd) =
      (coherence P.val)^2+(1-(coherence P.val)^2)*inner ℝ (contactTangent P e.val) (contactTangent P f.val) := by
  let c := coherence P.val
  let p := liftedPoint P.val u
  let x := contactTangent P e.val
  let y := contactTangent P f.val
  let r := Real.sqrt (1-c^2)
  have hpos : 0 ≤ 1-c^2 := (sub_pos.mpr
    ((sq_lt_one_iff₀ (coherence_nonneg P.val)).mpr P.property.coherence_lt_one)).le
  have hp : inner ℝ p p = 1 := by
    rw [real_inner_self_eq_norm_sq,norm_liftedPoint P.property.1,one_pow]
  have hpx : inner ℝ p x = 0 := by simpa only [p,x,e.property] using inner_contactTangent P e.val
  have hpy : inner ℝ p y = 0 := by simpa only [p,y,f.property] using inner_contactTangent P f.val
  have hxp : inner ℝ x p = 0 := (real_inner_comm p x).trans hpx
  rw [liftedPoint_eq_of_contactTangent P e.val,liftedPoint_eq_of_contactTangent P f.val,e.property,f.property]
  change inner ℝ (c • p+r • x) (c • p+r • y) = c^2+(1-c^2)*inner ℝ x y
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hp,hpy,hxp,
    mul_one,mul_zero,add_zero,zero_add]
  calc
    _ = c^2+r^2*inner ℝ x y := by ring
    _ = _ := by rw [show r^2 = 1-c^2 from Real.sq_sqrt hpos]

private theorem contact_gap_ge_arccos {N : ℕ} (P : LinePacking 3 N) (u : LiftedVertex N)
    (e f : OutgoingContactDart P u) (hef : e ≠ f) :
    Real.arccos (coherence P.val/(1+coherence P.val)) ≤
      Real.arccos (inner ℝ (contactTangent P e.val) (contactTangent P f.val)) := by
  apply Real.arccos_le_arccos
  let c := coherence P.val
  have hc₀ : 0 ≤ c := coherence_nonneg P.val
  have hden : 0 < 1+c := by linarith only [hc₀]
  have hsq : 0 < 1-c^2 := sub_pos.mpr ((sq_lt_one_iff₀ hc₀).mpr P.property.coherence_lt_one)
  have hne : e.val.snd ≠ f.val.snd := fun h => hef (Subtype.ext (SimpleGraph.Dart.ext _ _
    (Prod.ext (e.property.trans f.property.symm) h)))
  have hb := liftedPoint_inner_le_coherence P.property.1 hne
  rw [contact_neighbors_inner_eq_tangents P u e f] at hb
  have hval : (1-c^2)*(c/(1+c)) = c-c^2 := by field_simp; ring
  apply (mul_le_mul_iff_of_pos_left hsq).mp
  rw [hval]
  exact le_sub_iff_add_le'.mpr hb

/-- Across a complete cyclic order of a star, the shorter and longer
sector counts supply upper and lower bounds for the endpoint product. -/
theorem contact_neighbor_sector_bounds {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (u : LiftedVertex N) [Fintype (OutgoingContactDart P u)] (hn : 3 ≤ n)
    (w : Fin n ≃ OutgoingContactDart P u) (hw : ∀ i, ρ (w i).val = (w (finRotate n i)).val)
    (j : Fin n) :
    let c := coherence P.val
    let α := Real.arccos (c/(1+c))
    let F (k : ℕ) := c^2+(1-c^2)*Real.cos ((k : ℝ)*α)
    let g := inner ℝ (liftedPoint P.val (w ⟨0,by omega⟩).val.snd) (liftedPoint P.val (w j).val.snd)
    g ≤ F (min j.val (n-j.val)) ∧ 2*c^2-1 ≤ g ∧
      (3 ≤ max j.val (n-j.val) → F (max j.val (n-j.val)) ≤ g) := by
  let : NeZero n := ⟨by omega⟩
  let c := coherence P.val
  let α := Real.arccos (c/(1+c))
  have hden : 0 < 1+c := by change 0 < 1+coherence P.val; linarith only [hc]
  have hα : Real.pi/3 < α := by
    have h := (div_lt_iff₀ hden).mpr (by linarith only [P.property.coherence_lt_one] : c < 1/2*(1+c))
    have h' := Real.arccos_lt_arccos (le_trans (by norm_num) (div_nonneg hc.le hden.le)) h (by norm_num)
    rwa [← Real.cos_pi_div_three,Real.arccos_cos (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])] at h'
  let idx (k : ℕ) : Fin n := ⟨k%n,Nat.mod_lt _ (by omega)⟩
  have hidx (i : Fin n) : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hidx₀ : idx 0 = ⟨0,by omega⟩ := Fin.ext (Nat.zero_mod n)
  let E (k : ℕ) := w (idx k)
  let T (k : ℕ) := contactTangent P (E k).val
  have hsucc (k : ℕ) : idx (k+1) = finRotate n (idx k) := by
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add,Fin.val_one']
    change (k+1)%n = (k%n+1%n)%n
    rw [Nat.mod_add_mod,Nat.add_mod_mod]
  have hE (k : ℕ) : ρ (E k).val = (E (k+1)).val := by
    change ρ (w (idx k)).val = (w (idx (k+1))).val
    rw [hsucc]
    exact hw _
  have hT (k : ℕ) : inner ℝ (liftedPoint P.val u) (T k) = 0 := by
    simpa only [T,(E k).property] using inner_contactTangent P (E k).val
  have hpos (k : ℕ) : 0 < tripleDet (liftedPoint P.val u) (T k) (T (k+1)) := by
    simpa only [T,(E k).property] using ((hρ _ _).mp (hE k)).2.1
  let angle (k : ℕ) := Real.arccos (inner ℝ (T k) (T (k+1)))
  have hlower (k : ℕ) : α ≤ angle k := by
    apply contact_gap_ge_arccos P u
    intro h
    have he := w.injective h
    change idx k = idx (k+1) at he
    rw [hsucc] at he
    exact finRotate_ne_self_of_two_le (by omega) _ he.symm
  have hu : u ∈ (liftedContactGraph P.val).support := (SimpleGraph.mem_support _).mpr
    ⟨(w 0).val.snd,by simpa only [(w 0).property] using (w 0).val.adj⟩
  have hsum : ∑ k ∈ Finset.range n, angle k = 2*Real.pi := by
    have h := positive_contact_rotation_angle_sum P hc hstar ρ hρ u hu
    rw [← Equiv.sum_comp w] at h
    have hangle (i : Fin n) : angle i.val =
      Real.arccos (inner ℝ (contactTangent P (w i).val) (contactTangent P (ρ (w i).val))) := by
      simp only [angle,T,E,hsucc,hidx,hw]
    simpa only [← hangle,Fin.sum_univ_eq_sum_range] using h
  let θ := ∑ k ∈ Finset.range j.val, angle k
  have hl : (j.val : ℝ)*α ≤ θ := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range j.val) (fun k _ => hlower k)
  have hr : ((n-j.val : ℕ) : ℝ)*α ≤ 2*Real.pi-θ := by
    have h := Finset.sum_le_sum (s := Finset.range (n-j.val)) (fun k _ => hlower (j.val+k))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    have ht := Finset.sum_range_add angle j.val (n-j.val)
    rw [Nat.add_sub_of_le j.isLt.le,hsum] at ht
    change _ ≤ 2*Real.pi-(∑ k ∈ Finset.range j.val, angle k)
    linarith only [h,ht]
  have hcos := (inner_and_det_eq_cos_sin_sum_of_positive_tangent_turns
    (norm_liftedPoint P.property.1 u) T (fun _ => norm_contactTangent P _) hT hpos j.val).1
  have hθ : inner ℝ (contactTangent P (w ⟨0,by omega⟩).val) (contactTangent P (w j).val) = Real.cos θ := by
    change inner ℝ (contactTangent P (w (idx 0)).val) (contactTangent P (w (idx j.val)).val) = Real.cos θ at hcos
    rwa [hidx₀,hidx] at hcos
  have hb := cos_bounds_of_complementary_runs hα j.val (n-j.val) hl hr
  dsimp only
  rw [contact_neighbors_inner_eq_tangents P u,hθ]
  have hp : 0 ≤ 1-c^2 := (sub_pos.mpr
    ((sq_lt_one_iff₀ hc.le).mpr P.property.coherence_lt_one)).le
  refine ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.1 hp),?_,?_⟩
  · have h := add_le_add (le_refl (c^2)) (mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hp)
    linarith only [h]
  · intro h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb.2 h) hp)

end LinePackings
