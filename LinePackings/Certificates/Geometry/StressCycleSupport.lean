module

public import LinePackings.Certificates.Geometry.StressCycleEdges
public import LinePackings.Certificates.Geometry.StressCycleVariation
public import LinePackings.Certificates.Geometry.StressChains
public import LinePackings.Optimality.SecondOrderStressDescent

/-! # A nonnegative equilibrium supported on a negative four-cycle -/

@[expose] public section
namespace LinePackings.SignedFourCycle

private theorem next_twice_ne : ∀ i : Fin 4, i ≠ finRotate 4 (finRotate 4 i) := by decide
private theorem next_ne : ∀ i : Fin 4, i ≠ finRotate 4 i := by decide

private theorem edge_indices_unique {N : ℕ} {q : SignedFourCycle N} (hq : Function.Injective q.label)
    {i j : Fin 4} {a : PackingPair N} (hi : q.IsEdgeAt i a) (hj : q.IsEdgeAt j a) : i = j := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hq (congrArg Prod.fst (hi.symm.trans hj))
  · have h := hi.symm.trans hj
    exact False.elim (next_twice_ne i ((hq (congrArg Prod.fst h)).trans
      (congrArg (finRotate 4) (hq (congrArg Prod.snd h)).symm)))
  · have h := hj.symm.trans hi
    exact False.elim (next_twice_ne j ((hq (congrArg Prod.fst h)).trans
      (congrArg (finRotate 4) (hq (congrArg Prod.snd h)).symm)))
  · exact hq (congrArg Prod.snd (hi.symm.trans hj))

private theorem cycle_contact {N : ℕ} {q : SignedFourCycle N} {p : Fin N → Fin N → Option Bool}
    (hm : q.Matches p true) {X : Configuration 3 N} (hr : RealizesSignedGraph X (coherence X) p) (k : Fin 4) :
    (projectiveContactGraph X).Adj (q.label k) (q.label (finRotate 4 k)) := by
  have h := congrArg abs (hm.step hr k)
  have hs (b : Bool) : |signValue b| = 1 := by cases b <;> simp [signValue]
  rw [q.inner_lifts,abs_mul,abs_mul,hs,hs,one_mul,one_mul] at h
  refine (projectiveContactGraph_adj_iff ..).mpr ⟨(hm.1.ne (next_ne k)).symm,?_⟩
  split at h <;> simpa only [gram,Matrix.gram_apply,abs_neg,abs_of_nonneg (coherence_nonneg X)] using h

/-- The support alone forces both the exceptional coherence and equality
of consecutive weights. If the cycle's weighted second variation is
nonnegative, the full tangent field restricts to a rotation there. -/
theorem Matches.rotation_of_pure_cycle_stress {N : ℕ} {q : SignedFourCycle N}
    {p : Fin N → Fin N → Option Bool} (hm : q.Matches p true) (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (hr : RealizesSignedGraph P.val (coherence P.val) p)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (heq : ∀ i, ∑ a, w a • contactPairGradient P.val a.val i = 0)
    (hsupp : ∀ a, 0 < w a ↔ ∃ k : Fin 4, q.IsEdgeAt k a.val)
    (V : Configuration 3 N) (ht : ∀ i, inner ℝ (P.val i) (V i) = 0)
    (hvar : 0 ≤ ∑ a, w a * secondContactTerm P.val V a.val) :
    (coherence P.val)^2 = 1/2 ∧ ∃ axis : Space 3,
      ∀ i, (∃ a : IncidentContact P.val i, 0 < w a.val) → V i = spaceCross axis (P.val i) := by
  classical
  let X := P.val
  let c := coherence X
  let next := finRotate 4
  let A := ↥(contactsAt X c)
  choose right hr' using fun k => IncidentContact.exists_of_adj (cycle_contact hm hr k)
  choose left hl' using fun k => IncidentContact.exists_of_adj (cycle_contact hm hr k).symm
  let edge (k : Fin 4) : A := (right k).val
  have hdir (k) : q.IsEdgeAt k (edge k).val := by
    simpa only [IsEdgeAt,hr',edge] using (right k).endpoints
  have left_eq (k) : (left k).val = edge k := by
    apply Subtype.ext
    apply IsEdgeAt.unique (hb := hdir k)
    simpa only [IsEdgeAt,hl'] using (left k).endpoints.symm
  have hinj : Function.Injective edge := by
    intro i j h
    exact edge_indices_unique hm.1 (hdir i) (h.symm ▸ hdir j)
  have hpos (k) : 0 < w (edge k) := (hsupp _).mpr ⟨k,hdir k⟩
  have sep (k) : left k ≠ right (next k) := by
    intro h
    exact next_twice_ne k (hm.1 ((hl' k).symm.trans ((congrArg IncidentContact.other h).trans (hr' _))))
  have vanishes (k) (a : IncidentContact X (q.label (next k))) (h₁ : a ≠ left k) (h₂ : a ≠ right (next k)) :
      w a.val = 0 := by
    apply le_antisymm _ (hw _)
    apply le_of_not_gt
    intro hp
    obtain ⟨j,hj⟩ := (hsupp _).mp hp
    have hval : a.val = edge j := Subtype.ext (hj.unique (hdir j))
    rcases hj.endpoint a.property with hh | hh
    · exact h₂ (Subtype.ext ((hm.1 hh).symm ▸ hval))
    · have he : k = j := next.injective (hm.1 hh)
      subst j
      exact h₁ (Subtype.ext (hval.trans (left_eq k).symm))
  have same (k) : w (edge k) = w (edge (next k)) := by
    have hp : 0 < w (left k).val := left_eq k ▸ hpos k
    exact (left_eq k) ▸ (two_positive_contacts_balance P hc hstar w hw (heq _) _ _ (sep k) hp (vanishes k)).1
  let Y := q.lifts X
  let lift (k : Fin 4) : LiftedVertex N := (q.label k,q.sheet k)
  have adj {i j : Fin 4} (hne : i ≠ j) (hprod : inner ℝ (Y i) (Y j) = c) :
      (liftedContactGraph X).Adj (lift i) (lift j) :=
    ⟨fun h => hne (hm.1 (congrArg Prod.fst h)),hprod⟩
  have a01 := adj (i:=0) (j:=1) (by decide) (hm.step hr 0)
  have a12 := adj (i:=1) (j:=2) (by decide) (hm.step hr 1)
  have a23 := adj (i:=2) (j:=3) (by decide) (hm.step hr 2)
  have a30 : (liftedContactGraph X).Adj (lift 3) (liftedAntipode (lift 0)) := by
    refine ⟨fun h => (by decide : (3:Fin 4) ≠ 0) (hm.1 (congrArg Prod.fst h)),?_⟩
    have h : inner ℝ (Y 3) (Y 0) = -c := hm.step hr 3
    rw [liftedPoint_antipode,inner_neg_right]
    exact neg_eq_iff_eq_neg.mpr h
  have step (k : Fin 4) (a b : Bool)
      (ha : (liftedContactGraph X).Adj (lift (next k)) (q.label k,a))
      (hb : (liftedContactGraph X).Adj (lift (next k)) (q.label (next (next k)),b)) :
      liftedPoint X (q.label (next (next k)),b) =
        (2*c) • Y (next k) - liftedPoint X (q.label k,a) := by
    have hp : 0 < w (left k).val := left_eq k ▸ hpos k
    have h := two_positive_contacts_lifted_step P hc hstar (lift (next k)) w hw (heq _) (left k) (right (next k))
      (sep k) hp (vanishes k) a b (hl' k ▸ ha) (hr' _ ▸ hb)
    simpa only [hl',hr',next,c,X,Y,SignedFourCycle.lifts,lift] using h
  have h1 : Y 2 = (2*c) • Y 1 - Y 0 := step 0 _ _ a01.symm a12
  have h3 : -Y 0 = (2*c) • Y 3 - Y 2 := (liftedPoint_antipode X (lift 0)).symm.trans (step 2 _ _ a23.symm a30)
  have eq1 : (2*c) • Y 1 = Y 2 + Y 0 := (eq_sub_iff_add_eq.mp h1).symm
  have eq3 : (2*c) • Y 3 = Y 2 - Y 0 := by rw [← eq_sub_iff_add_eq.mp h3]; abel
  have normY (k) : ‖Y k‖ = 1 := q.lifts_unit P.property.1 k
  have e1 := congrArg (fun z : Space 3 => ‖z‖^2) eq1
  have e3 := congrArg (fun z : Space 3 => ‖z‖^2) eq3
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,normY,one_pow,mul_one,
    norm_add_sq_real,norm_sub_sq_real] at e1 e3
  have hc2 : c^2 = 1/2 := by nlinarith only [e1,e3]
  have all_equal (k : Fin 4) : w (edge k) = w (edge 0) := by
    have h01 : w (edge 0) = w (edge 1) := same 0
    have h12 : w (edge 1) = w (edge 2) := same 1
    have h23 : w (edge 2) = w (edge 3) := same 2
    fin_cases k
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact ((h01.trans h12).trans h23).symm
  let term (k : Fin 4) := 2 * inner ℝ (X (q.label k)) (X (q.label (next k))) *
    inner ℝ (V (q.label k)) (V (q.label (next k))) - c^2*(‖V (q.label k)‖^2 + ‖V (q.label (next k))‖^2)
  have hterm (k) : secondContactTerm X V (edge k).val = term k := by
    rcases hdir k with h | h
    · simp only [secondContactTerm,term,h,next,c]
    · simp only [secondContactTerm,h,term,c,next]
      rw [real_inner_comm (X (q.label k)) (X (q.label (finRotate 4 k))),
        real_inner_comm (V (q.label k)) (V (q.label (finRotate 4 k))),add_comm (‖_‖^2)]
  have total : ∑ a, w a * secondContactTerm X V a.val = w (edge 0) * q.secondVariation X V := by
    calc
      _ = ∑ a ∈ Finset.univ.image edge, w a * secondContactTerm X V a.val := by
        apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro a _ ha
        have hwz : w a = 0 := by
          apply le_antisymm _ (hw _)
          apply le_of_not_gt
          intro hp
          obtain ⟨k,hk⟩ := (hsupp _).mp hp
          exact ha (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Subtype.ext ((hdir k).unique hk)⟩)
        rw [hwz,zero_mul]
      _ = ∑ k, w (edge k) * secondContactTerm X V (edge k).val := Finset.sum_image hinj.injOn
      _ = w (edge 0) * q.secondVariation X V := by
        change _ = w (edge 0) * ∑ k, term k
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [all_equal k,hterm k]
  have hnon : 0 ≤ w (edge 0) * q.secondVariation X V := total ▸ hvar
  obtain ⟨hn,he⟩ := hm.exceptional_stress X V P.property.1 hr hc2 ht
  obtain ⟨axis,haxis⟩ := he (le_antisymm hn (nonneg_of_mul_nonneg_right hnon (hpos 0)))
  refine ⟨hc2,axis,?_⟩
  rintro i ⟨a,ha⟩
  obtain ⟨k,hk⟩ := (hsupp a.val).mp ha
  rcases hk.endpoint a.property with h | h <;> rw [h] <;> exact haxis _

end LinePackings.SignedFourCycle
