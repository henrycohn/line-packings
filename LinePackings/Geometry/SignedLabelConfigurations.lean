module

public import LinePackings.Geometry.SignedLabelEquivalences
public import LinePackings.Geometry.Contact.SignedContacts
public import LinePackings.Optimality.LinePackingBounds

/-! # The same packing in the canonical projective labels and sheets

Every new representative is the explicit signed original representative.
The whole lifted configuration and its exact adjacency are transported by
the same formula on all labels, including unused isolated labels.
-/

public section

namespace LinePackings

theorem exists_signed_label_configuration {d N : ℕ} (P : LinePacking d N)
    (ν : Equiv.Perm (Fin N)) (ε : Fin N → Bool) :
    ∃ Y : Configuration d N,
      (∀ i, Y i = signValue (ε (ν.symm i)) • P.val (ν.symm i)) ∧
      Congruent P.val Y ∧ IsLinePacking Y ∧ coherence Y = coherence P.val ∧
      (∀ v : LiftedVertex N,
        liftedPoint Y (ν v.1,v.2.xor (ε v.1)) = liftedPoint P.val v) ∧
      ∀ u v : LiftedVertex N,
        (liftedContactGraph Y).Adj (ν u.1,u.2.xor (ε u.1)) (ν v.1,v.2.xor (ε v.1)) ↔
          (liftedContactGraph P.val).Adj u v := by
  let Y : Configuration d N := fun i => signValue (ε (ν.symm i)) • P.val (ν.symm i)
  have hCongruent : Congruent P.val Y :=
    (congruent_reindex P.val ν.symm).trans
      (congruent_signs (P.val ∘ ν.symm) (fun i => signValue (ε (ν.symm i)))
        (fun i => signValue_unit _))
  have hCoherence : coherence Y = coherence P.val := hCongruent.coherence_eq.symm
  have hUnit (i : Fin N) : ‖Y i‖ = 1 := by
    dsimp only [Y]
    cases ε (ν.symm i) <;>
      simpa only [signValue,Bool.false_eq_true,ite_false,ite_true,one_smul,neg_one_smul,norm_neg]
        using P.property.1 (ν.symm i)
  have hPoint (v : LiftedVertex N) :
      liftedPoint Y (ν v.1,v.2.xor (ε v.1)) = liftedPoint P.val v := by
    dsimp only [liftedPoint,Y]
    rw [ν.symm_apply_apply]
    cases v.2 <;> cases ε v.1 <;>
      simp only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
        signValue,Bool.false_eq_true,ite_false,ite_true,one_smul,neg_one_smul,neg_neg]
  obtain ⟨E,hE,_hEanti⟩ := exists_signed_label_equivalence ν ε
  have hPointE (v : LiftedVertex N) : liftedPoint Y (E v) = liftedPoint P.val v := by
    rw [hE]
    exact hPoint v
  have hYinjective : Function.Injective (liftedPoint Y) := by
    intro u v huv
    have hOriginal : liftedPoint P.val (E.symm u) = liftedPoint P.val (E.symm v) := by
      rw [← hPointE,← hPointE,E.apply_symm_apply,E.apply_symm_apply]
      exact huv
    exact E.symm.injective (liftedPoint_injective P.property hOriginal)
  have hPacking : IsLinePacking Y := by
    refine ⟨hUnit,?_⟩
    intro i j hij
    constructor
    · intro h
      have hEq : (i,false) = (j,false) := hYinjective (by exact h)
      exact hij (congrArg Prod.fst hEq)
    · intro h
      have hEq : (i,false) = (j,true) := hYinjective (by exact h)
      exact hij (congrArg Prod.fst hEq)
  refine ⟨Y,(fun _ => rfl),hCongruent,hPacking,hCoherence,hPoint,?_⟩
  intro u v
  have hNe : (ν u.1,u.2.xor (ε u.1)) ≠ (ν v.1,v.2.xor (ε v.1)) ↔ u ≠ v := by
    rw [← hE u,← hE v]
    exact E.injective.ne_iff
  change (_ ≠ _ ∧ inner ℝ (liftedPoint Y _) (liftedPoint Y _) = coherence Y) ↔ _
  rw [hNe,hPoint,hPoint,hCoherence]
  rfl

end LinePackings
