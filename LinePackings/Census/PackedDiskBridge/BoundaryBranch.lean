module

public import LinePackings.Census.PackedDiskBridge.FreshBranch
import Mathlib.Data.Nat.Bitwise

/-! # Following the next old boundary edge in the packed search

Boundary reuse changes the open path and its seen masks. The signed graph
and its degrees remain fixed, including when the last vertex is full.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

def nextLabel (q : PS) : ℕ := (q.B >>> (5*(q.lo+1))) &&& 31

noncomputable def boundaryChild (p : Par) (q : PS) : PS :=
  let v := nextLabel q
  tailKid p q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.kr q.nx q.seen q.seenN q.faces
    v (q.lo+1) ((p.qt >>> (5*v)) &&& 31) ((p.sh >>> v) &&& 1)

private theorem lowBit_eq_zero {n i : ℕ} (h : n.testBit i = false) : (n >>> i) &&& 1 = 0 := by
  have hc : (n >>> i) &&& (2^1-1) = (n >>> i)%2 := Nat.and_two_pow_sub_one_eq_mod _ 1
  change (n >>> i) &&& (2^1-1) = 0
  rw [hc, Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_shiftRight, Nat.add_zero, h]

theorem boundaryChild_mem_kidsX (p : Par) (q : PS)
    (hlen : q.plen < p.F) (hfr : q.frn = 0) (hpos : q.lo+1 < q.L)
    (hunseen : q.seenN.testBit (nextLabel q) = false) :
    boundaryChild p q ∈ kidsX p q := by
  obtain ⟨P,M,V,B,H,L,rest,path,l,u,sa,lo,fr,frH,frn,kr,nx,seen,seenN,faces⟩ := q
  dsimp only [nextLabel] at hlen hfr hpos hunseen ⊢
  let v := (B >>> (5*(lo+1))) &&& 31
  let kid := tailKid p P M V B H L rest path l kr nx seen seenN faces v (lo+1)
    ((p.qt >>> (5*v)) &&& 31) ((p.sh >>> v) &&& 1)
  have hu : (seenN >>> v) &&& 1 = 0 := lowBit_eq_zero hunseen
  have hsum : (1-(p.F-l)+frn) + (1-(L-(lo+1))+((seenN >>> v) &&& 1)) = 0 := by omega
  have htest : Nat.beq ((1-(p.F-l)+frn) + (1-(L-(lo+1))+((seenN >>> v) &&& 1))) 0 = true := by
    rw [hsum]
    rfl
  have reuse (tail : List PS) :
      kid ∈ reuseNext p P M V B H L rest path l lo frn kr nx seen seenN faces tail v := by
    change kid ∈ Bool.rec (motive := fun _ => List PS) tail (kid :: tail)
      (Nat.beq ((1-(p.F-l)+frn) + (1-(L-(lo+1))+((seenN >>> v) &&& 1))) 0)
    rw [htest]
    exact List.mem_cons_self
  have hs : Nat.beq L 0 = false := beq_eq_false_iff_ne.mpr (by omega : L ≠ 0)
  have hf : Nat.beq l p.F = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlen)
  have unsaturated (base br : ℕ) :
      kid ∈ kidsN2 p P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces base br := by
    simp only [kidsN2, hf]
    cases Nat.ble 3 l
    · exact reuse _
    · exact mem_close_tail (reuse _)
  have saturated :
      kid ∈ kidsU p P M V B H L rest path l lo frn kr nx seen seenN faces := by
    unfold kidsU
    exact mem_branch _ (reuse _) (mem_finish_tail (reuse _))
  simp only [boundaryChild, nextLabel, kidsX, hs, kidsF, kidsN]
  exact mem_branch _ (unsaturated _ _) saturated

end LinePackings.Census.PackedDiskBridge
