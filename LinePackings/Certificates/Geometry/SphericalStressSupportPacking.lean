module

public import LinePackings.Certificates.Geometry.SphericalStressSupportCycles
public import LinePackings.Certificates.Geometry.StressCycleEdges
public import LinePackings.Certificates.Geometry.StressDarts
import Mathlib.Data.Fintype.Pi

/-! # The signed four-cycle recovered from the positive support of a packing -/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census

private def oddBit (d : ℕ) : Bool := decide (d % 2 = 1)

private theorem oddBit_add (m n : ℕ) : oddBit (m+n) = (oddBit m).xor (oddBit n) := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [oddBit,Nat.add_mod,hm,hn]

private theorem four_sheets (d : Fin 4 → ℕ) (h : (d 0 + d 1 + d 2 + d 3) % 2 = 1) :
    ∃ sheet : Fin 4 → Bool, ∀ i, ((if i = 3 then true else false).xor (sheet i)).xor
      (sheet (finRotate 4 i)) = oddBit (d i) := by
  have choose : ∀ b : Fin 4 → Bool, (((b 0).xor (b 1)).xor (b 2)).xor (b 3) = true →
      ∃ sheet : Fin 4 → Bool, ∀ i, ((if i = 3 then true else false).xor (sheet i)).xor
        (sheet (finRotate 4 i)) = b i := by decide +kernel
  apply choose (fun i => oddBit (d i))
  rw [← oddBit_add, ← oddBit_add, ← oddBit_add, oddBit, h]
  rfl

private theorem reverse_parts {d : ℕ} (hd : d < 288) :
    rev d / 24 = LinePackings.Certificates.Map.hd d ∧ LinePackings.Certificates.Map.hd (rev d) = d/24 := by
  change (24*(d%24/2)+2*(d/24)+d%2)/24 = d%24/2 ∧
    (24*(d%24/2)+2*(d/24)+d%2)%24/2 = d/24
  omega

/-- Convert every packed dart and its sign to actual labels. The contact-pair
statement identifies exactly the four positive weights, including zero
weights on contacts of the packing that are outside the cycle. -/
theorem NegativeFourSupport.exists_signedFourCycle {N t : ℕ} {X : Configuration 3 N}
    (hn : N ≤ 12) {e : CatalogueRotation N} (ht : PackedDartsAgree N t e)
    {w : (contactsAt X (coherence X)) → ℝ} (hS : ∀ d, stressDarts X w d → Dart t d)
    (h : NegativeFourSupport (stressDarts X w)) :
    ∃ q : SignedFourCycle N, q.Matches e.pattern true ∧
      ∀ p : contactsAt X (coherence X), 0 < w p ↔ ∃ k, q.IsEdgeAt k p.val := by
  obtain ⟨d,hinj,hstep,hodd,hsupp⟩ := h
  have positive (k : Fin 4) : stressDarts X w (d k) := (hsupp _).mpr ⟨k,Or.inl rfl⟩
  have dart (k : Fin 4) : Dart t (d k) := hS _ (positive k)
  let v (k : Fin 4) : Fin N := ⟨d k/24,(ht.ends _ (dart k)).1.trans_le (ht.order.trans_le ht.fits)⟩
  obtain ⟨sheet, hsheet⟩ := four_sheets d hodd
  let q : SignedFourCycle N := ⟨v,sheet⟩
  have between (k : Fin 4) (a b : Fin N) (eqn : contactDartCode X a b = d k) :
      (a,b) = (v k,v (finRotate 4 k)) := by
    obtain ⟨ha,hb⟩ := contactDartCode_parts hn X a b
    exact Prod.ext (Fin.ext (ha.symm.trans (congrArg (·/24) eqn)))
      (Fin.ext (hb.symm.trans ((congrArg hd eqn).trans (hstep k))))
  refine ⟨q, ⟨fun i j he => hinj (congrArg Fin.val he), fun k => ?_⟩, ?_⟩
  · let j : Fin N := ⟨hd (d k),(ht.ends _ (dart k)).2.trans_le (ht.order.trans_le ht.fits)⟩
    have hj : j = v (finRotate 4 k) := Fin.ext (hstep k)
    have hg : e.pattern (v k) j = some (oddBit (d k)) := ht.pattern (dart k)
    exact (hj ▸ hg).trans (congrArg some (hsheet k).symm)
  · have hasEdge (k : Fin 4) : ∃ p : contactsAt X (coherence X), 0 < w p ∧ q.IsEdgeAt k p.val := by
      obtain ⟨a,p,he,hp⟩ := positive k
      have ep := p.endpoints
      have ee := between k a p.other he.symm
      refine ⟨p.val,hp, ep.imp (fun h => h.trans ee) (fun h => h.trans (congrArg Prod.swap ee))⟩
    intro p
    constructor
    · intro hp
      let a : IncidentContact X p.val.val.1 := ⟨p,Or.inl rfl⟩
      have ha : a.other = p.val.val.2 := by simp only [IncidentContact.other,a,ite_true]
      have sp : stressDarts X w (contactDartCode X p.val.val.1 p.val.val.2) :=
        ⟨_,a,by rw [ha],hp⟩
      obtain ⟨k,fwd | back⟩ := (hsupp _).mp sp
      · exact ⟨k,Or.inl (between k _ _ fwd)⟩
      · have rev := reverse_parts ((dart_iff.mp (dart k)).1)
        obtain ⟨i,j⟩ := contactDartCode_parts hn X p.val.val.1 p.val.val.2
        exact ⟨k,Or.inr (Prod.ext
          (Fin.ext (i.symm.trans ((congrArg (·/24) back).trans (rev.1.trans (hstep k)))))
          (Fin.ext (j.symm.trans ((congrArg hd back).trans rev.2))))⟩
    · rintro ⟨k,hk⟩
      obtain ⟨p',hpos,he⟩ := hasEdge k
      exact (show p' = p from Subtype.ext (he.unique hk)) ▸ hpos

end LinePackings.Certificates
