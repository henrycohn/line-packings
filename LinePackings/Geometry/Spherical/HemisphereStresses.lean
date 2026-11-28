module

public import LinePackings.Geometry.Gram.GroundedMatrices
public import LinePackings.Optimality.TrivalentStressSupport
public import LinePackings.Geometry.Contact.FullContactFlexes
public import LinePackings.Geometry.Circles.TwoCircleReconstruction
public import LinePackings.Geometry.Contact.ContactNeighborDeterminants
import Mathlib.Tactic.Linarith

/-! # Positive stresses from a hemispherical complement

Delete two labels and choose signs so the remaining contact graph is positive.
The normal to the plane of the deleted vectors is a signed null vector of
the restricted stress matrix. Face-side signs, and equilibrium on the matching of
unknown signs, certify that the normal has a single weak sign on this block.
-/

@[expose] public section

namespace LinePackings.PatternStress

open Matrix

variable {N : ℕ}

def Between (e : PackingPair N) (i j : Fin N) : Prop :=
  e.val = (i,j) ∨ e.val = (j,i)

instance (e : PackingPair N) (i j : Fin N) : Decidable (Between e i j) := by
  unfold Between
  infer_instance

def Edge.negative {p : Pattern N} (e : Edge p) : Bool :=
  (p e.val.val.1 e.val.val.2).get (Option.isSome_iff_ne_none.mpr e.property)

structure Grounding (N k : ℕ) where
  pole₁ : Fin N
  pole₂ : Fin N
  vertex : Fin (k+1) → Fin N
  switch : Fin (k+1) → Bool
  direct : Fin (k+1) → Bool
  parent : Fin k → Fin (k+1)
  partner : Fin (k+1) → Fin (k+1)

def Grounding.Valid {p : Pattern N} {k m : ℕ} (g : Grounding N k) (f : Fin (m+1) → Edge p) : Prop :=
  g.pole₁ ≠ g.pole₂ ∧ (∀ i j, g.vertex i = g.vertex j → i = j) ∧
  (∀ i, i = g.pole₁ ∨ i = g.pole₂ ∨ ∃ j, g.vertex j = i) ∧
  (∀ i j (e : Edge p), Between e.val (g.vertex i) (g.vertex j) →
    e.negative = (g.switch i).xor (g.switch j)) ∧
  (∀ i, g.parent i < i.succ ∧ ∃ j, Between (f j).val (g.vertex (g.parent i)) (g.vertex i.succ)) ∧
  (∀ i, ∃ j, Incident (f j).val (g.vertex i)) ∧
  (∀ i j, g.direct i = false → j ≠ i → j ≠ g.partner i →
    g.direct j = false → ∀ e : Edge p, ¬Between e.val (g.vertex i) (g.vertex j))


instance {p : Pattern N} {k m : ℕ} (g : Grounding N k) (f : Fin (m+1) → Edge p) :
    Decidable (g.Valid f) := by
  let inst (P : Edge p → Prop) [DecidablePred P] : Decidable (∀ e, P e) := Fintype.decidableForallFintype
  letI := inst
  unfold Grounding.Valid
  infer_instance

/-- Equilibrium puts all linear height functions in the kernel of the stress. -/
theorem position_range_le_kernel (X : Configuration 3 N)
    (w : (contactsAt X (coherence X)) → ℝ)
    (heq : ∀ i, ∑ e, w e • contactPairGradient X e.val i = 0) :
    LinearMap.range (positionColumnMap X) ≤ LinearMap.ker (contactStressMatrix X w).mulVecLin := by
  rintro _ ⟨u,rfl⟩
  have h : positionColumnMap X u = ∑ k : Fin 3, u k • (fun i => X i k) := by
    funext i
    simp only [positionColumnMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, Real.inner_apply]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  apply LinearMap.mem_ker.mpr
  rw [h, map_sum]
  simp only [map_smul, Matrix.mulVecLin_apply, contactStressMatrix_mulVec_coordinate_eq_zero X w heq,
    smul_zero, Finset.sum_const_zero]

private theorem cross_ne_zero (P : LinePacking 3 N) {i j : Fin N} (hij : i ≠ j) :
    spaceCross (P.val i) (P.val j) ≠ 0 := by
  let a := P.val i
  let b := P.val j
  have hdot (x y : Space 3) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    simp only [PiLp.inner_apply,Real.inner_apply,dotProduct]
  have hnorm : ‖spaceCross a b‖^2 = 1-(inner ℝ a b)^2 := by
    rw [← real_inner_self_eq_norm_sq, hdot, spaceCross, WithLp.ofLp_toLp, cross_dot_cross]
    rw [← hdot, ← hdot, ← hdot, ← hdot, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      P.property.1 i, P.property.1 j, real_inner_comm b a]
    ring
  have hlt : |inner ℝ a b| < 1 := (abs_inner_le_coherence P.val hij).trans_lt P.property.coherence_lt_one
  have hpos := sub_pos.mpr (by simpa only [sq_abs, one_pow] using
    (sq_lt_sq₀ (abs_nonneg (inner ℝ a b)) (by norm_num : (0:ℝ) ≤ 1)).mpr hlt)
  intro hz
  change spaceCross a b = 0 at hz
  rw [hz, norm_zero, zero_pow (by decide)] at hnorm
  exact hpos.ne' hnorm.symm

private theorem stress_between {p : Pattern N} (X : Configuration 3 N)
    (hr : RealizesSignedGraph X (coherence X) p) (w : (contactsAt X (coherence X)) → ℝ)
    (e : Edge p) {i j : Fin N} (hb : Between e.val i j) :
    contactStressMatrix X w i j = -w (contactEquiv hr e) * (signValue e.negative * coherence X) := by
  have h := hr e.val.val.1 e.val.val.2 e.val.property.ne
  have hp : p e.val.val.1 e.val.val.2 = some e.negative := (Option.some_get _).symm
  rw [hp] at h
  have hi : inner ℝ (X e.val.val.1) (X e.val.val.2) = signValue e.negative * coherence X := by
    cases hs : e.negative <;> simpa [hs, SignedEntry, signValue, gram, Matrix.gram_apply] using h
  have hm := contactStressMatrix_apply_contact X w (contactEquiv hr e)
  change contactStressMatrix X w e.val.val.1 e.val.val.2 = -w (contactEquiv hr e) * _ at hm
  rw [show inner ℝ (X (contactEquiv hr e).val.val.1) (X (contactEquiv hr e).val.val.2) = _ from hi] at hm
  rcases hb with he | he
  · rw [he] at hm; exact hm
  · rw [he] at hm; exact ((contactStressMatrix_isSymm X w).apply j i).trans hm

private theorem stress_away {p : Pattern N} (X : Configuration 3 N)
    (hr : RealizesSignedGraph X (coherence X) p) (w : (contactsAt X (coherence X)) → ℝ)
    {i j : Fin N} (hij : i ≠ j) (h : ∀ e : Edge p, ¬Between e.val i j) :
    contactStressMatrix X w i j = 0 := by
  have ordered {u v : Fin N} (huv : u < v) (hn : ∀ e : Edge p, ¬Between e.val u v) :
      contactStressMatrix X w u v = 0 := by
    apply contactStressMatrix_apply_noncontact X w huv
    intro he
    let pair : PackingPair N := ⟨(u,v),huv⟩
    have hmem : pair ∈ contactsAt X (coherence X) := mem_contactsAt.mpr he
    exact hn ⟨pair, (edge_iff hr pair).mpr hmem⟩ (Or.inl rfl)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ordered hlt h
  · exact ((contactStressMatrix_isSymm X w).apply j i).trans
      (ordered hgt (fun e hb => h e hb.symm))

/-- A missing sign follows from the row equation when all adjacent signs are known. -/
private theorem nonneg_of_harmonic_row {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ}
    {h : κ → ℝ} (hz : A *ᵥ h = 0) (i : κ) (hd : 0 < A i i)
    (hrest : ∀ j, j ≠ i → A i j * h j ≤ 0) : 0 ≤ h i := by
  classical
  have he : A i i * h i + ∑ j ∈ Finset.univ.erase i, A i j * h j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => A i j * h j) (Finset.mem_univ i)]
    exact congrFun hz i
  have hn := Finset.sum_nonpos (fun j (hj : j ∈ Finset.univ.erase i) => hrest j (Finset.ne_of_mem_erase hj))
  exact nonneg_of_mul_nonneg_right (by linarith only [he, hn]) hd

private theorem nonneg_of_matching_rows {κ : Type*} [Fintype κ] {A : Matrix κ κ ℝ}
    {h : κ → ℝ} (hz : A *ᵥ h = 0) (direct : κ → Bool)
    (known : ∀ i, direct i = true → 0 ≤ h i)
    (off : ∀ i j, i ≠ j → A i j ≤ 0) (diag : ∀ i, 0 < A i i)
    (dominates : ∀ i j, i ≠ j → 0 < A i i + A i j)
    (missing : ∀ i, direct i = false → ∃ p, ∀ j, j ≠ i → j ≠ p → direct j = false → A i j = 0)
    (t : κ) : 0 ≤ h t := by
  classical
  by_contra! ht
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset κ) h ⟨t, Finset.mem_univ _⟩
  have hi := (hmin t (Finset.mem_univ t)).trans_lt ht
  have hu : direct i = false := by
    cases he : direct i
    · rfl
    · exact ((known i he).not_gt hi).elim
  obtain ⟨p, hp⟩ := missing i hu
  have hrest (j : κ) (hji : j ≠ i) (hjp : j ≠ p) : A i j * h j ≤ 0 := by
    cases hd : direct j
    · rw [hp j hji hjp hd, zero_mul]
    · exact mul_nonpos_of_nonpos_of_nonneg (off i j hji.symm) (known j hd)
  by_cases hip : i = p
  · subst p
    exact (nonneg_of_harmonic_row hz i (diag i) (fun j hj => hrest j hj hj)).not_gt hi
  have hm : A i p * h p ≤ A i p * h i :=
    mul_le_mul_of_nonpos_left (hmin p (Finset.mem_univ _)) (off i p hip)
  have hsum : (∑ j, A i j * h j) ≤ A i i * h i + A i p * h p := by
    calc
      _ ≤ ∑ j, ((if j = i then A i i * h i else 0) + (if j = p then A i p * h p else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hji : j = i
        · subst j; simp [hip]
        by_cases hjp : j = p
        · subst j; simp [Ne.symm hip]
        simpa [hji,hjp] using hrest j hji hjp
      _ = _ := by simp [Finset.sum_add_distrib]
  have hzero : ∑ j, A i j * h j = 0 := congrFun hz i
  have hneg := mul_neg_of_pos_of_neg (dominates i p hip) hi
  linarith only [hsum, hzero, hm, (add_mul (A i i) (A i p) (h i)) ▸ hneg]

/-- All signs come from the actual positions. One overall orientation is
allowed. The remaining hypotheses are finite properties of the edge pattern. -/
theorem Grounding.stress_form {p : Pattern N} {k m : ℕ} (g : Grounding N k)
    (f : Fin (m+1) → Edge p) (hf : SpansStress f) (hg : g.Valid f)
    (P : LinePacking 3 N) (hcut : 1/2 < coherence P.val) (hstar : StrictContactStars P.val)
    (hr : RealizesSignedGraph P.val (coherence P.val) p)
    (seed : Fin 3 → Fin N) (hspan : Submodule.span ℝ (Set.range (P.val ∘ seed)) = ⊤)
    (hdim : N ≤ 3+k) (b : Bool)
    (hside : ∀ i, g.direct i = true → 0 ≤ signValue (g.switch i) * (signValue b *
      tripleDet (P.val g.pole₁) (P.val g.pole₂) (P.val (g.vertex i))))
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hn : ∃ e, 0 < w e) (heq : ∀ i, ∑ e, w e • contactPairGradient P.val e.val i = 0) :
    (contactStressMatrix P.val w).PosSemidef ∧
      LinearMap.ker (contactStressMatrix P.val w).mulVecLin = LinearMap.range (positionColumnMap P.val) := by
  classical
  have hc : 0 < coherence P.val := (by norm_num : (0:ℝ) < 1/2).trans hcut
  obtain ⟨hpq, hinj, hcover, hsign, hparent, hincident, hmissing⟩ := hg
  let X := P.val
  let M := contactStressMatrix X w
  let e : Fin (k+1) ↪ Fin N := ⟨g.vertex, fun {_ _} => hinj _ _⟩
  let s := fun i => signValue (g.switch i)
  let A := signedPrincipal M e s
  let normal := signValue b • spaceCross (X g.pole₁) (X g.pole₂)
  let v := positionColumnMap X normal
  let h := fun i => s i * v (e i)
  let U := LinearMap.range (positionColumnMap X)
  have hs i : s i * s i = 1 := by cases hb : g.switch i <;> simp [s, hb, signValue]
  have hcol := position_range_le_kernel X w heq
  have hval i : v i = signValue b * tripleDet (X g.pole₁) (X g.pole₂) (X i) := by
    rw [show v i = inner ℝ (X i) normal from rfl, real_inner_smul_right, inner_spaceCross_eq_tripleDet,
      tripleDet_cyclic]
  have hsupport j (hj : j ∉ Set.range e) : v j = 0 := by
    rcases hcover j with h₁ | h₂ | hj'
    · rw [h₁, hval, tripleDet_self_left, mul_zero]
    · rw [h₂, hval, tripleDet_self_right, mul_zero]
    · exact (hj hj').elim
  have hnonzero : v ≠ 0 := by
    intro hv
    have hn0 : normal = 0 := (positionColumnMap_injective_of_span seed hspan)
      (hv.trans (map_zero _).symm)
    exact (smul_ne_zero (by cases b <;> simp [signValue] : signValue b ≠ 0) (cross_ne_zero P hpq)) hn0
  have hne : h ≠ 0 := by
    intro hz
    apply hnonzero
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hj
      have ha : s a * v (e a) = 0 := congrFun hz a
      exact (mul_eq_zero.mp ha).resolve_left (fun h0 => by simpa [h0] using hs a)
    · exact hsupport j hj
  have hz : A *ᵥ h = 0 := signedPrincipal_mulVec_null e s hs
    (LinearMap.mem_ker.mp (hcol ⟨normal,rfl⟩)) hsupport
  have hsp := positive_on_spine f hf P hc hstar hr w hw hn heq
  have hentry {i j} (a : Edge p) (hab : Between a.val (e i) (e j)) :
      A i j = -w (contactEquiv hr a) * coherence X := by
    have he := stress_between X hr w a hab
    have hsg := hsign i j a hab
    change s i * (contactStressMatrix X w (e i) (e j)) * s j = _
    rw [he, hsg]
    cases hi : g.switch i <;> cases hj : g.switch j <;> simp [s, hi, hj, signValue]
  have hzero {i j} (hij : i ≠ j) (hnone : ∀ a : Edge p, ¬Between a.val (e i) (e j)) : A i j = 0 := by
    change s i * (contactStressMatrix X w (e i) (e j)) * s j = 0
    rw [stress_away X hr w (e.injective.ne hij) hnone, mul_zero, zero_mul]
  have hoff i j (hij : i ≠ j) : A i j ≤ 0 := by
    by_cases hx : ∃ a : Edge p, Between a.val (e i) (e j)
    · obtain ⟨a,ha⟩ := hx
      rw [hentry a ha]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hw _)) hc.le
    · exact (hzero hij (not_exists.mp hx)).le
  have hM := contactStressMatrix_isSymm X w
  have hconn := negativeEntryGraph_connected_of_parents (A := A) (signedPrincipal_isSymm hM e s)
    g.parent (fun i => (hparent i).1) (fun i => by
      obtain ⟨j,hj⟩ := (hparent i).2
      rw [hentry (f j) hj]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hsp j)) hc)
  have hdiag i : 0 < A i i := by
    obtain ⟨j,hij⟩ := hincident i
    let : Fintype (IncidentContact X (e i)) := Fintype.ofFinite _
    let a : IncidentContact X (e i) := ⟨contactEquiv hr (f j), hij⟩
    have hsum : 0 < ∑ t : IncidentContact X (e i), w t.val :=
      (hsp j).trans_le (Finset.single_le_sum (f := fun t : IncidentContact X (e i) => w t.val)
        (fun t _ => hw _) (Finset.mem_univ a))
    change 0 < s i * M (e i) (e i) * s i
    rw [mul_right_comm, hs, one_mul]
    change 0 < contactStressMatrix X w (e i) (e i)
    rw [contactStressMatrix_apply_diag]
    exact mul_pos (sq_pos_of_pos hc) hsum
  have hknown i (hd : g.direct i = true) : 0 ≤ h i := by
    change 0 ≤ s i * v (e i)
    rw [hval]
    exact hside i hd
  have hdom i j (hij : i ≠ j) : 0 < A i i + A i j := by
    by_cases ha : ∃ a : Edge p, Between a.val (e i) (e j)
    · obtain ⟨a,hab⟩ := ha
      have hinc : Incident a.val (e i) := by
        rcases hab with ha | ha
        · exact Or.inl (congrArg Prod.fst ha)
        · exact Or.inr (congrArg Prod.snd ha)
      let : Fintype (IncidentContact X (e i)) := Fintype.ofFinite _
      let t : IncidentContact X (e i) := ⟨contactEquiv hr a, hinc⟩
      let total := ∑ t : IncidentContact X (e i), w t.val
      have hhalf : 2 * w (contactEquiv hr a) ≤ total :=
        (incident_contact_stress_bounds P hc hstar (e i) w hw (heq _)).1 t
      have hd : A i i = (coherence X)^2 * total := by
        change s i * M (e i) (e i) * s i = _
        rw [mul_right_comm, hs, one_mul]
        exact contactStressMatrix_apply_diag X w _
      have htotal : 0 < total := pos_of_mul_pos_right (hd ▸ hdiag i) (sq_nonneg _)
      have hmargin := mul_pos (sub_pos.mpr hcut) htotal
      rw [hd, hentry a hab]
      have hbound : 0 < coherence X * total - w (contactEquiv hr a) := by
        linarith only [sub_mul (coherence X) (1/2) total ▸ hmargin, hhalf]
      nlinarith only [mul_pos hc hbound]
    · rw [hzero hij (not_exists.mp ha), add_zero]
      exact hdiag i
  have hall := nonneg_of_matching_rows hz g.direct hknown hoff hdiag hdom (fun i hi => by
    exact ⟨g.partner i, fun j hji hjp hd => hzero hji.symm (hmissing i j hi hji hjp hd)⟩)
  have hdimU : Module.finrank ℝ U = 3 := by
    rw [LinearMap.finrank_range_of_inj (positionColumnMap_injective_of_span seed hspan)]
    simp [Space]
  exact stress_posSemidef_of_grounded_block M hM U hcol e s hs hoff hconn hall hne hz
    (by simpa only [Fintype.card_fin, hdimU] using hdim)

/-- A sparse full core and three distinct positive neighbours provide the
size, spanning and activity conditions of the second-variation theorem. -/
def SparseCore (p : Pattern N) (center : Fin N) (seed : Fin 3 → Fin N) : Prop :=
  Fintype.card (Edge p) + 3 ≤ 2*N ∧ (∀ i, ∃ j, i ≠ j ∧ p i j ≠ none) ∧
  (∀ i j, seed i = seed j → i = j) ∧
  ∀ i, center ≠ seed i ∧ p center (seed i) = some false

instance (p : Pattern N) (center : Fin N) (seed : Fin 3 → Fin N) :
    Decidable (SparseCore p center seed) := by unfold SparseCore; infer_instance

theorem Grounding.not_local_min {p : Pattern N} {k m : ℕ} (g : Grounding N k)
    (f : Fin (m+1) → Edge p) (hf : SpansStress f) (hg : g.Valid f)
    (hdim : N ≤ 3+k) (center : Fin N) (seed : Fin 3 → Fin N) (hcore : SparseCore p center seed)
    (P : LinePacking 3 N) (hlo : 1/2 < coherence P.val) (hhi : coherence P.val ≤ 3/4)
    (hstar : StrictContactStars P.val) (hr : RealizesSignedGraph P.val (coherence P.val) p)
    (b : Bool) (hside : ∀ i, g.direct i = true → 0 ≤ signValue (g.switch i) * (signValue b *
      tripleDet (P.val g.pole₁) (P.val g.pole₂) (P.val (g.vertex i)))) :
    ¬ IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} P.val := by
  obtain ⟨hsize, hdeg, hinj, hseed⟩ := hcore
  have hc : 0 < coherence P.val := (by norm_num : (0:ℝ) < 1/2).trans hlo
  have hcontact i : inner ℝ (P.val center) (P.val (seed i)) = coherence P.val := by
    have h := hr center (seed i) (hseed i).1
    rw [(hseed i).2] at h
    exact h
  have hdet := nine_div_224_le_contact_neighbor_gram_det (P.val ∘ seed) hlo.le hhi (P.property.1 center)
    (fun i => P.property.1 _) hcontact (fun i j h => (le_abs_self _).trans
      (abs_inner_le_coherence P.val (fun he => h (hinj i j he))))
  have hspan : Submodule.span ℝ (Set.range (P.val ∘ seed)) = ⊤ :=
    (Matrix.linearIndependent_of_det_gram_ne_zero ((by norm_num : (0:ℝ) < 9/224).trans_le hdet).ne'
      ).span_eq_top_of_card_eq_finrank (by simp [Space])
  have hactive i : (contactNeighbors P.val i).Nonempty := by
    obtain ⟨j,hji,hp⟩ := hdeg i
    obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hp
    have h := hr i j hji
    rw [hq] at h
    refine ⟨j, mem_contactNeighbors.mpr ⟨hji.symm, ?_⟩⟩
    cases q
    · rw [show inner ℝ (P.val i) (P.val j) = coherence P.val from h, abs_of_nonneg hc.le]
    · rw [show inner ℝ (P.val i) (P.val j) = -coherence P.val from h, abs_neg, abs_of_nonneg hc.le]
  apply not_isLocalMinOn_of_posSemidef_stresses P hc hstar hactive seed hspan
  · rwa [← Fintype.card_congr (contactEquiv hr)]
  · exact g.stress_form f hf hg P hlo hstar hr seed hspan hdim b hside

end LinePackings.PatternStress
