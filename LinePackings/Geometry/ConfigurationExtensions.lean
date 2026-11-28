module

public import LinePackings.Congruence
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-! # Extending actual core congruences to one additional vector -/

@[expose] public section

namespace LinePackings

def extendPermutation {N : ℕ} (e : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N+1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

theorem extendPermutation_castSucc {N : ℕ} (e : Equiv.Perm (Fin N)) (i : Fin N) :
    extendPermutation e i.castSucc = (e i).castSucc := by
  simp [extendPermutation]

theorem extendPermutation_last {N : ℕ} (e : Equiv.Perm (Fin N)) :
    extendPermutation e (Fin.last N) = Fin.last N := by
  simp [extendPermutation]

theorem Congruent.exists_snoc {d N : ℕ} {P Q : Configuration d N}
    (h : Congruent P Q) (z : Space d) :
    ∃ w : Space d, ‖w‖ = ‖z‖ ∧ Congruent (Fin.snoc P z) (Fin.snoc Q w) := by
  obtain ⟨U,e,ε,hε,hQ⟩ := h
  refine ⟨U z,U.norm_map z,U,extendPermutation e,Fin.snoc ε 1,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last,true_or]
    | cast i => simpa only [Fin.snoc_castSucc] using hε i
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [extendPermutation_last,Fin.snoc_last,one_smul]
    | cast i => simpa only [extendPermutation_castSucc,Fin.snoc_castSucc] using hQ i

theorem congruent_snoc_sign {d N : ℕ} (P : Configuration d N) (z : Space d) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) : Congruent (Fin.snoc P z) (Fin.snoc P (ε • z)) := by
  refine ⟨LinearIsometryEquiv.refl ℝ _,Equiv.refl _,Fin.snoc (fun _ => 1) ε,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hε
    | cast i => simp only [Fin.snoc_castSucc,true_or]
  · intro i
    cases i using Fin.lastCases <;>
      simp only [Fin.snoc_last,Fin.snoc_castSucc,Equiv.refl_apply,one_smul] <;> rfl

theorem congruent_snoc_of_core_symmetry {d N : ℕ} (P : Configuration d N)
    (U : Space d ≃ₗᵢ[ℝ] Space d) (e : Equiv.Perm (Fin N)) (ε : Fin N → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hU : ∀ i, U (P i) = ε i • P (e i)) (z : Space d) :
    Congruent (Fin.snoc P z) (Fin.snoc P (U z)) := by
  refine ⟨U,extendPermutation e.symm,Fin.snoc (fun i => ε (e.symm i)) 1,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last,true_or]
    | cast i => simpa only [Fin.snoc_castSucc] using hε (e.symm i)
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [extendPermutation_last,Fin.snoc_last,one_smul]
    | cast i =>
      simp only [extendPermutation_castSucc,Fin.snoc_castSucc,hU,smul_smul,
        Equiv.apply_symm_apply]
      rcases hε (e.symm i) with h | h <;> simp only [h,one_mul,neg_mul,neg_neg,one_smul]

theorem coherence_restrict_castSucc {d N : ℕ} (P : Configuration d (N+1)) :
    coherence (fun i : Fin N => P i.castSucc) ≤ coherence P := by
  apply (coherence_le_iff _ (coherence_nonneg P)).mpr
  intro i j hij
  exact abs_inner_le_coherence P (fun h => hij (Fin.castSucc_inj.mp h))

end LinePackings
