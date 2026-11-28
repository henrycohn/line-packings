module

public import LinePackings.Geometry.Contact.ContactArcAntipodes
public import LinePackings.Census.OrderedPairs
import LinePackings.Geometry.Contact.LiftedContactStars
import Mathlib.Tactic.Linarith

/-! # A projective contact edge has precisely its two antipodal lifts

Positive coherence rules out mixed choices of endpoint sheets. Unordered
projective endpoint equality therefore gives only reversal and antipodes.
-/

public section

namespace LinePackings

theorem contactDart_eq_or_antipode_of_labels {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (e f : ContactDart P)
    (hfst : e.fst.1 = f.fst.1) (hsnd : e.snd.1 = f.snd.1) :
    f = e ∨ f = contactDartAntipode P e := by
  rcases liftedVertex_eq_or_antipode_of_fst_eq hfst with hp | hp <;>
    rcases liftedVertex_eq_or_antipode_of_fst_eq hsnd with hq | hq
  · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext hp hq))
  · have h := f.adj.2
    rw [hp,hq,liftedPoint_antipode,inner_neg_right,e.adj.2] at h
    linarith only [hc,h]
  · have h := f.adj.2
    rw [hp,hq,liftedPoint_antipode,inner_neg_left,e.adj.2] at h
    linarith only [hc,h]
  · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext hp hq))

theorem contactDart_eq_or_symm_or_antipode_of_projective_pair {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (e f : ContactDart P)
    (hpair : (e.fst.1 = f.fst.1 ∧ e.snd.1 = f.snd.1) ∨
      (e.fst.1 = f.snd.1 ∧ e.snd.1 = f.fst.1)) :
    f = e ∨ f = e.symm ∨ f = contactDartAntipode P e ∨
      f = (contactDartAntipode P e).symm := by
  rcases hpair with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · rcases contactDart_eq_or_antipode_of_labels P hc e f hp hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases contactDart_eq_or_antipode_of_labels P hc e f.symm hp hq with h | h
    · exact Or.inr (Or.inl (by simpa only [SimpleGraph.Dart.symm_symm] using congrArg SimpleGraph.Dart.symm h))
    · exact Or.inr (Or.inr (Or.inr (by simpa only [SimpleGraph.Dart.symm_symm] using congrArg SimpleGraph.Dart.symm h)))

theorem contactDart_eq_or_symm_of_name_pair {N : ℕ} (P : LinePacking 3 N)
    (name : LiftedVertex N → ℕ) (used : Set (LiftedVertex N)) (hinj : Set.InjOn name used)
    (e f : ContactDart P) (hefst : e.fst ∈ used) (hesnd : e.snd ∈ used)
    (hffst : f.fst ∈ used) (hfsnd : f.snd ∈ used)
    (hpair : Census.orderedPair (name e.fst) (name e.snd) =
      Census.orderedPair (name f.fst) (name f.snd)) : f = e ∨ f = e.symm := by
  rcases (Census.orderedPair_eq_iff _ _ _ _).mp hpair with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext (hinj hffst hefst hp.symm) (hinj hfsnd hesnd hq.symm)))
  · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext (hinj hffst hesnd hq.symm) (hinj hfsnd hefst hp.symm)))

end LinePackings
