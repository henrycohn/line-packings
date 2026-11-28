module

public import LinePackings.Certificates.Geometry.StressRotations
public import LinePackings.Geometry.Contact.ContactStressStars
import Mathlib.Tactic.Ring

/-! # Three positive contacts determine rotation without orientation hints

The three neighbors, directed toward the same lift, have equal positive
height on the unit sphere. They are linearly independent. Taking a
determinant of the equilibrium equation then proves that the center
and each two of them are linearly independent as well.
-/

public section
namespace LinePackings

private theorem tripleDet_middle_scale (s : ℝ) (x y z : Space 3) :
    tripleDet x (s • y) z = s * tripleDet x y z := by
  rw [tripleDet_cyclic,tripleDet_smul_left,← tripleDet_cyclic x y z]

theorem tripleDet_ne_zero_of_three_contact_neighbors {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) {i : Fin N} (a b d : IncidentContact P.val i)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    tripleDet (P.val a.other) (P.val b.other) (P.val d.other) ≠ 0 := by
  let c := coherence P.val
  let sign (v : IncidentContact P.val i) := inner ℝ (P.val i) (P.val v.other) / c
  let Y (v : IncidentContact P.val i) := sign v • P.val v.other
  have habs (v : IncidentContact P.val i) : |inner ℝ (P.val i) (P.val v.other)| = c :=
    ((projectiveContactGraph_adj_iff ..).mp v.contact_adj).2
  have unitSign (v) : |sign v| = 1 := by
    dsimp only [sign]
    rw [abs_div,habs,abs_of_pos hc,div_self hc.ne']
  have unitY (v) : ‖Y v‖ = 1 := by
    dsimp only [Y]
    rw [norm_smul,Real.norm_eq_abs,unitSign,P.property.1,mul_one]
  have disj {v w : IncidentContact P.val i} (h : v ≠ w) : Y v ≠ Y w := by
    have hne := IncidentContact.other_injective.ne h
    have hlt := (abs_inner_le_coherence P.val hne).trans_lt P.property.coherence_lt_one
    have he : |inner ℝ (Y v) (Y w)| < 1 := by
      simp only [Y,real_inner_smul_left,real_inner_smul_right,abs_mul,unitSign,one_mul]
      exact hlt
    intro hh
    rw [hh,real_inner_self_eq_norm_sq,unitY,one_pow,abs_one] at he
    exact he.false
  let height : Space 3 →L[ℝ] ℝ := c⁻¹ • innerSL ℝ (P.val i)
  have hh (v) : height (Y v) = 1 := by
    change c⁻¹ * inner ℝ (P.val i) (sign v • P.val v.other) = 1
    rw [real_inner_smul_right]
    dsimp only [sign]
    calc
      _ = (sign v)^2 := by dsimp only [sign]; ring
      _ = |sign v|^2 := (sq_abs _).symm
      _ = 1 := by rw [unitSign,one_pow]
  have hn := tripleDet_ne_zero_of_common_height (unitY a) (unitY b) (unitY d)
    (disj hab) (disj had) (disj hbd) height (hh _) (hh _) (hh _)
  intro hz
  apply hn
  simp only [Y,tripleDet_smul_left,tripleDet_middle_scale,tripleDet_smul_right,hz,mul_zero]

/-- Three distinct neighbors of one contact star span space, even before
any sign changes of the projective representatives. -/
theorem span_of_three_contact_neighbors {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) {i : Fin N}
    (v : Fin 3 → IncidentContact P.val i) (hv : Function.Injective v) :
    Submodule.span ℝ (Set.range (fun j => P.val (v j).other)) = ⊤ := by
  have hd := tripleDet_ne_zero_of_three_contact_neighbors P hc (v 0) (v 1) (v 2)
    (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
  have h := (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hd)).2
  have hvec : ![P.val (v 0).other,P.val (v 1).other,P.val (v 2).other] = (fun j => P.val (v j).other) := by
    ext j k
    fin_cases j <;> rfl
  rwa [hvec] at h

theorem span_of_three_contact_labels {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) {i : Fin N} (v : Fin 3 → Fin N) (hv : Function.Injective v)
    (he : ∀ j, (projectiveContactGraph P.val).Adj i (v j)) :
    Submodule.span ℝ (Set.range (P.val ∘ v)) = ⊤ := by
  choose e he' using fun j => IncidentContact.exists_of_adj (he j)
  have hinj : Function.Injective e := fun j k h =>
    hv ((he' j).symm.trans ((congrArg IncidentContact.other h).trans (he' k)))
  simpa only [he',Function.comp_def] using span_of_three_contact_neighbors P hc e hinj

/-- If a linear velocity field on a set of lines is a full-contact flex,
two stars with three supported neighbors apiece make the velocity on this
set one angular velocity. Any contact between supported vertices can be
used, including one of weight zero. -/
theorem axis_on_support_of_two_contact_stars {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (V : Configuration 3 N) (S : Fin N → Prop)
    (B : Space 3 →ₗ[ℝ] Space 3) (hB : ∀ i, S i → V i = B (P.val i))
    (ht : ∀ i, inner ℝ (P.val i) (V i) = 0)
    (hf : ∀ i j, (projectiveContactGraph P.val).Adj i j →
      inner ℝ (P.val i) (V j) + inner ℝ (P.val j) (V i) = 0)
    {i j : Fin N} (hij : i ≠ j) (hi : S i) (hj : S j)
    (a b : Fin 3 → Fin N) (ha : Function.Injective a) (hb : Function.Injective b)
    (hea : ∀ k, (projectiveContactGraph P.val).Adj i (a k)) (heb : ∀ k, (projectiveContactGraph P.val).Adj j (b k))
    (hsa : ∀ k, S (a k)) (hsb : ∀ k, S (b k)) :
    ∃ axis : Space 3, ∀ k, S k → V k = spaceCross axis (P.val k) := by
  have edge (v u : Fin N) (hv : S v) (hu : S u) (he : (projectiveContactGraph P.val).Adj v u) :
      inner ℝ (B (P.val v)) (P.val u) + inner ℝ (P.val v) (B (P.val u)) = 0 := by
    have hcomm : inner ℝ (V v) (P.val u) = inner ℝ (P.val u) (V v) := real_inner_comm _ _
    rw [← hB v hv,← hB u hu,hcomm,add_comm]
    exact hf v u he
  obtain ⟨axis,haxis⟩ := rotation_axis_of_two_spanning_stars B (P.property.1 i) (P.property.1 j)
    ((abs_inner_le_coherence P.val hij).trans_lt P.property.coherence_lt_one)
    (P.val ∘ a) (P.val ∘ b) (span_of_three_contact_labels P hc a ha hea) (span_of_three_contact_labels P hc b hb heb)
    (fun k => edge _ _ hi (hsa k) (hea k)) (fun k => edge _ _ hj (hsb k) (heb k))
    (fun k => by change inner ℝ (P.val (a k)) (B (P.val (a k))) = 0; rw [← hB _ (hsa k)]; exact ht _)
  exact ⟨axis,fun k hk => (hB k hk).trans (haxis _)⟩

/-- At stress degree three, the three tangent directions are pairwise
nonparallel even if the full contact degree is higher. The equilibrium
comes from the complete contact list of the actual packing. -/
theorem tripleDet_ne_zero_at_three_positive_contacts {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) {i : Fin N} (w : (contactsAt P.val (coherence P.val)) → ℝ)
    (heq : ∑ p, w p • contactPairGradient P.val p.val i = 0)
    (a b d : IncidentContact P.val i) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hd : 0 < w d.val)
    (hout : ∀ v : IncidentContact P.val i, v ≠ a → v ≠ b → v ≠ d → w v.val = 0) :
    tripleDet (P.val i) (P.val a.other) (P.val b.other) ≠ 0 := by
  classical
  let : Fintype (IncidentContact P.val i) := Fintype.ofFinite _
  let L := tripleDetForm (P.val a.other) (P.val b.other)
  intro hz
  have hi : L (P.val i) = 0 := (tripleDet_cyclic (P.val i) _ _).symm.trans hz
  have form (v : IncidentContact P.val i) : L (contactPairGradient P.val v.val.val i) =
      inner ℝ (P.val i) (P.val v.other) * L (P.val v.other) := by
    simp only [v.gradient,map_smul,map_sub,hi,smul_eq_mul,mul_zero,sub_zero]
  have hsum := congrArg L (incident_contact_equilibrium i w heq)
  rw [map_sum,map_zero] at hsum
  simp only [map_smul,smul_eq_mul,form] at hsum
  rw [Finset.sum_eq_single d] at hsum
  · have hsign : inner ℝ (P.val i) (P.val d.other) ≠ 0 := by
      have h := ((projectiveContactGraph_adj_iff ..).mp d.contact_adj).2
      intro h₀
      rw [h₀,abs_zero] at h
      exact hc.ne' h.symm
    exact (mul_ne_zero hd.ne' (mul_ne_zero hsign (tripleDet_ne_zero_of_three_contact_neighbors P hc a b d hab had hbd))) hsum
  · intro v _ hv
    by_cases ha : v = a
    · subst v; simp only [L,tripleDetForm_apply,tripleDet_self_left,mul_zero]
    by_cases hb : v = b
    · subst v; simp only [L,tripleDetForm_apply,tripleDet_self_right,mul_zero]
    · rw [hout v ha hb hv,zero_mul]
  · simp

/-- On a support with a degree-three vertex, its three positive weights
supply all determinant signs needed for the binary-quadratic test. -/
theorem axis_on_support_of_three_weighted_neighbors {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (V : Configuration 3 N) (S : Fin N → Prop)
    (B : Space 3 →ₗ[ℝ] Space 3) (hB : ∀ i, S i → V i = B (P.val i))
    (ht : ∀ i, inner ℝ (P.val i) (V i) = 0)
    (hf : ∀ i j, (projectiveContactGraph P.val).Adj i j →
      inner ℝ (P.val i) (V j) + inner ℝ (P.val j) (V i) = 0)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) {i : Fin N} (hi : S i)
    (heq : ∑ a, w a • contactPairGradient P.val a.val i = 0)
    (e : Fin 3 → IncidentContact P.val i) (hinj : Function.Injective e)
    (hp : ∀ j, 0 < w (e j).val) (hs : ∀ j, S (e j).other)
    (hout : ∀ a : IncidentContact P.val i, a ≠ e 0 → a ≠ e 1 → a ≠ e 2 → w a.val = 0) :
    ∃ axis : Space 3, ∀ k, S k → V k = spaceCross axis (P.val k) := by
  let det := tripleDet_ne_zero_at_three_positive_contacts P hc w heq
  have t01 := det (e 0) (e 1) (e 2) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hp 2) hout
  have t02 := det (e 0) (e 2) (e 1) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hp 1)
    (fun a h0 h2 h1 => hout a h0 h1 h2)
  have t12 := det (e 1) (e 2) (e 0) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hp 0)
    (fun a h1 h2 h0 => hout a h0 h1 h2)
  have tan (j : Fin N) (hj : S j) : inner ℝ (P.val j) (B (P.val j)) = 0 := (hB j hj) ▸ ht j
  have move (j : Fin 3) : inner ℝ (B (P.val i)) (P.val (e j).other) +
      inner ℝ (P.val i) (B (P.val (e j).other)) = 0 := by
    have hcomm : inner ℝ (V i) (P.val (e j).other) = inner ℝ (P.val (e j).other) (V i) := real_inner_comm _ _
    rw [← hB i hi,← hB _ (hs j),hcomm,add_comm]
    exact hf _ _ (e j).contact_adj
  obtain ⟨axis,haxis⟩ := rotation_axis_of_three_neighbor_directions B t01 t02 t12 (tan i hi)
    (tan _ (hs 0)) (tan _ (hs 1)) (tan _ (hs 2)) (move 0) (move 1)
  exact ⟨axis,fun k hk => (hB k hk).trans (haxis _)⟩

end LinePackings
