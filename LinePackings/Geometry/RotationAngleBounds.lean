module

public import LinePackings.Geometry.Peeling.BoundedCatalogueSectors
public import LinePackings.Geometry.Contact.ContactFanValues
public import LinePackings.Geometry.Gram.GramCertificates
import Mathlib.Tactic.Linarith

/-! # Scalar enclosures from the cyclic contact stars and pairs of triangles -/

@[expose] public section

namespace LinePackings.Census.RotationSector
open RationalBounds GramCertificates
variable {N cap : ℕ}

def shortCount (row : RotationSector N) : Fin 5 :=
  ⟨min row.target (row.neighbors.length-row.target)%5, Nat.mod_lt _ (by decide)⟩

def longCount (row : RotationSector N) : ℕ := max row.target (row.neighbors.length-row.target)

def interval (row : RotationSector N) (I : Interval) : Interval :=
  let long := row.longCount
  (if 3 ≤ long then contactFanValue I.1 ⟨long%5,Nat.mod_lt _ (by decide)⟩
    else (subInterval (mulInterval (point 2) (squareInterval I)) (point 1)).1,
    contactFanValue I.2 row.shortCount)

theorem inner_liftedPoint_signs {X : Configuration 3 N} (a b : LiftedVertex N) :
    signValue (a.2.xor b.2)*inner ℝ (liftedPoint X a) (liftedPoint X b) = gram X a.1 b.1 := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  cases s <;> cases t <;> simp [liftedPoint,signValue,gram,Matrix.gram_apply]

theorem product_mem {P : LinePacking 3 N} {cycle : ℕ} (leaf : BoundedPeelingLeaf P cycle cap)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {w : RotationWitness N} {entry : CatalogueRotation N} (hm : w.Matches entry cycle leaf.state)
    (row : RotationSector N) (valid : row.Valid entry) {I : Interval}
    (hlo : 3/5 ≤ I.1) (hI : Mem I (coherence P.val)) :
    let a := decodeRotationVertex (row.neighbors.getD 0 row.center)
    let b := decodeRotationVertex (row.neighbors.getD row.target row.center)
    let X : Configuration 3 N := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
    Mem (signedInterval (a.2.xor b.2) (row.interval I)) (gram X a.1 b.1) := by
  let X : Configuration 3 N := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
  let c := coherence P.val
  let n := row.neighbors.length
  let a := decodeRotationVertex (row.neighbors.get ⟨0,by have := valid.1; omega⟩)
  let b := decodeRotationVertex (row.neighbors.get ⟨row.target,valid.2.2.2.1⟩)
  let g := inner ℝ (liftedPoint X a) (liftedPoint X b)
  let m := min row.target (n-row.target)
  let l := row.longCount
  let F (j : ℕ) := c^2+(1-c^2)*Real.cos ((j : ℝ)*Real.arccos (c/(1+c)))
  have hgeo : g ≤ F m ∧ 2*c^2-1 ≤ g ∧ (3 ≤ l → F l ≤ g) :=
    leaf.rotation_sector_bounds hc hstar hm row valid
  obtain ⟨hmin,hn,hj₀,hj,_,_,_⟩ := valid
  have hm : m < 5 := (min_le_left _ _).trans_lt (hj.trans_le hn)
  have hlong : l < 5 := by
    change max row.target (n-row.target) < 5
    exact max_lt (hj.trans_le hn) (by omega)
  have hcast : (3/5 : ℝ) ≤ (I.1 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hlo
  have hF (j : ℕ) (hj : j < 5) : contactFanValue c ⟨j%5,Nat.mod_lt _ (by decide)⟩ = F j := by
    simpa only [F,Fin.val_mk,Nat.mod_eq_of_lt hj] using
      contactFanValue_eq_cos hc.le ⟨j%5,Nat.mod_lt _ (by decide)⟩
  have hmem : Mem (row.interval I) g := by
    constructor
    · show ((row.interval I).1 : ℝ) ≤ g
      unfold interval
      dsimp only
      split
      · rename_i hl
        rw [ratCast_contactFanValue]
        have h := contactFanValue_mono hcast hI.1 (⟨l%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)
        exact (h.trans_eq (hF l hlong)).trans (hgeo.2.2 hl)
      · have hI : Mem (subInterval (mulInterval (point 2) (squareInterval I)) (point 1))
            (2*c^2-1) := by
          simpa only [point,Rat.cast_ofNat,Rat.cast_one] using
            mem_subInterval (mem_mulInterval (exact_mem 2) (mem_squareInterval hI)) (exact_mem 1)
        exact hI.1.trans hgeo.2.1
    · show g ≤ ((row.interval I).2 : ℝ)
      change g ≤ ((contactFanValue I.2 row.shortCount : ℚ) : ℝ)
      rw [ratCast_contactFanValue]
      have h := contactFanValue_mono (hcast.trans hI.1) hI.2 row.shortCount
      exact (hgeo.1.trans_eq (hF m hm).symm).trans h
  have hG := mem_signedInterval (a.2.xor b.2) hmem
  change Mem _ (signValue (a.2.xor b.2)*inner ℝ (liftedPoint X a) (liftedPoint X b)) at hG
  rw [inner_liftedPoint_signs] at hG
  simpa only [a,b,X,List.get_eq_getElem,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < row.neighbors.length),
    List.getElem?_eq_getElem hj, Option.getD_some] using hG

end LinePackings.Census.RotationSector

namespace LinePackings.Census

variable {N : ℕ}
structure AngleFan (N : ℕ) where
  center : Fin (2*N)
  first : Fin (2*N)
  middle : Fin (2*N)
  last : Fin (2*N)

def AngleFan.labels (f : AngleFan N) : Fin 4 → LiftedVertex N :=
  ![decodeRotationVertex f.center,decodeRotationVertex f.first,decodeRotationVertex f.middle,decodeRotationVertex f.last]

def AngleFan.Valid (f : AngleFan N) (entry : CatalogueRotation N) : Prop :=
  (∀ i j : Fin 4, (f.labels i).1 = (f.labels j).1 → i = j) ∧
  entry.LiftedContact f.center f.first ∧ entry.LiftedContact f.first f.middle ∧
  entry.LiftedContact f.middle f.last ∧ entry.LiftedContact f.last f.center ∧
  entry.LiftedContact f.center f.middle

instance AngleFan.decidableValid (f : AngleFan N) (entry : CatalogueRotation N) : Decidable (f.Valid entry) := by
  unfold AngleFan.Valid
  infer_instance

theorem AngleFan.metric {X : Configuration 3 N} {c : ℝ} {entry : CatalogueRotation N}
    (f : AngleFan N) (hv : f.Valid entry) (hX : IsLinePacking X) (hc : 0 < c)
    (hreal : RealizesSignedGraph X c entry.pattern) :
    let v := fun i => liftedPoint X (f.labels i)
    inner ℝ (v 1) (v 3) = contactFanValue c 2 ∧
      tripleDet (v 0) (v 1) (v 3) = (2*c/(1+c))*tripleDet (v 0) (v 1) (v 2) := by
  let v := fun i => liftedPoint X (f.labels i)
  obtain ⟨hinj,h01,h12,h23,h30,h02⟩ := hv
  have hlift (i j : Fin 4) (hne : i ≠ j)
      (h : entry.pattern (f.labels i).1 (f.labels j).1 = some ((f.labels i).2.xor (f.labels j).2)) :
      inner ℝ (v i) (v j) = c := by
    let a := f.labels i
    let b := f.labels j
    have e := hreal a.1 b.1 (fun he => hne (hinj i j he))
    change SignedEntry (inner ℝ (X a.1) (X b.1)) c (entry.pattern a.1 b.1) at e
    have he : entry.pattern a.1 b.1 = some (a.2.xor b.2) := h
    rw [he] at e
    change inner ℝ (liftedPoint X a) (liftedPoint X b) = c
    rcases a with ⟨r,s⟩
    rcases b with ⟨t,u⟩
    cases s <;> cases u
    · exact e
    · change inner ℝ (X r) (-X t) = c
      rw [inner_neg_right]
      exact neg_eq_iff_eq_neg.mpr e
    · change inner ℝ (-X r) (X t) = c
      rw [inner_neg_left]
      exact neg_eq_iff_eq_neg.mpr e
    · change inner ℝ (-X r) (-X t) = c
      rw [inner_neg_neg]
      exact e
  have hne {i j : Fin 4} (h : i ≠ j) : v i ≠ v j :=
    fun e => h (hinj _ _ (congrArg Prod.fst (liftedPoint_injective hX e)))
  exact two_triangle_fan_metric hc v (fun i => norm_liftedPoint hX.1 (f.labels i))
    (hlift 0 1 (by decide) h01) (hlift 1 2 (by decide) h12) (hlift 2 3 (by decide) h23)
    (hlift 3 0 (by decide) h30) (hlift 0 2 (by decide) h02) (hne (by decide)) (hne (by decide))

end LinePackings.Census
