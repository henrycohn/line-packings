module

public import LinePackings.Geometry.Contact.ContactArcParameterFibers
public import LinePackings.Geometry.Topology.CyclicIntervalParameters

/-! # The complete parameter kernel of a simple cyclic contact-edge family

Distinct original cyclic vertices exclude opposite directed occurrences.
The shared-arc kernel then identifies exactly the standard circle seams.
-/

public section

namespace LinePackings

theorem contactCyclicArcs_eq_iff {N n : ℕ} (P : LinePacking 3 N) (hn : 3 ≤ n)
    (d : Fin n → ContactDart P)
    (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hinj : Function.Injective (fun i => (d i).fst))
    (i j : Fin n) (s t : unitInterval) :
    contactArcParam P (d i) s = contactArcParam P (d j) t ↔
      cyclicIntervalPoint i s = cyclicIntervalPoint j t := by
  have hdinj : Function.Injective d := fun _ _ h => hinj (congrArg (fun e : ContactDart P => e.fst) h)
  have hrev (a b : Fin n) : d a ≠ (d b).symm := by
    intro h
    have hf := congrArg (fun e : ContactDart P => e.fst) h
    have hs := congrArg (fun e : ContactDart P => e.snd) h
    change (d a).fst = (d b).snd at hf
    change (d a).snd = (d b).fst at hs
    rw [hhead] at hf hs
    have hab : a = finRotate n b := hinj hf
    have hba : finRotate n a = b := hinj hs
    exact finRotate_twice_ne_self_of_three_le hn a (by rw [hba,← hab])
  rw [cyclicIntervalPoint_eq_iff]
  constructor
  · intro h
    rcases (contactArcParam_eq_iff P (d i) (d j) s t).mp h with
      ⟨hd,hst⟩ | ⟨hd,_⟩ | ⟨hs,ht,hv⟩ | ⟨hs,ht,hv⟩ | ⟨hs,ht,hv⟩ | ⟨hs,ht,hv⟩
    · exact Or.inl ⟨hdinj hd,hst⟩
    · exact False.elim (hrev i j hd)
    · exact Or.inl ⟨hinj hv,hs.trans ht.symm⟩
    · rw [hhead] at hv
      exact Or.inr (Or.inr ⟨hs,ht,hinj hv⟩)
    · rw [hhead] at hv
      exact Or.inr (Or.inl ⟨hs,ht,hinj hv⟩)
    · rw [hhead,hhead] at hv
      exact Or.inl ⟨(finRotate n).injective (hinj hv),hs.trans ht.symm⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · rfl
    · rw [contactArcParam_one,contactArcParam_zero,hhead]
    · rw [contactArcParam_zero,contactArcParam_one,hhead]

end LinePackings
