module

public import LinePackings.Census.PackedDiskBridge.FreshBranch
public import LinePackings.Census.PackedDiskBridge.EdgeMasks
public import LinePackings.Census.PackedDiskBridge.Insertions

/-! # Closing an exposed face in the packed recursion

A path of length at least three may close along its last boundary edge at any
degree. Closing across a new edge also checks the target degree, short signed
walks, and the order-eleven common-neighbor filter.
-/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

def closingVertex (p : Par) (q : PS) : Nat := (p.qt >>> (5 * (q.path &&& 31))) &&& 31
def closingSheet (p : Par) (q : PS) : Nat := (p.sh >>> (q.path &&& 31)) &&& 1

/-- The closing edge has already appeared on the current disk boundary. -/
noncomputable def closeExisting (p : Par) (q : PS) (tail : List PS) : List PS :=
  finish p q.P q.M q.V q.plen q.path q.seen q.kr q.rest q.nx q.faces tail

/-- The closing edge is new in the disk. Insert it with the sign of its two sheets. -/
noncomputable def closeAcross (p : Par) (q : PS) (tail : List PS) : List PS :=
  let v := closingVertex p q
  let s := q.sa ^^^ closingSheet p q
  let inc := edgeIncrement q.u v
  closeNew2 p q.B q.H q.L q.rest q.path q.plen q.u q.lo q.fr q.frH q.frn q.kr q.nx q.seen q.faces v tail
    (q.P + (1-s)*inc) (q.M + s*inc) (q.V + ((1 <<< (16*q.u)) + (1 <<< (16*v))))

private theorem prepend_append {α : Type} (b : Bool) (f : List α → List α)
    (hf : ∀ t, f t = f [] ++ t) (t : List α) :
    Bool.rec (motive := fun _ => List α) t (f t) b =
      Bool.rec (motive := fun _ => List α) [] (f []) b ++ t := by
  cases b
  · rfl
  · exact hf t

private theorem finish2_append {p P M plen path kr rest nx faces sp V} (tail : List PS) :
    finish2 p P M plen path kr rest nx faces tail sp V =
      finish2 p P M plen path kr rest nx faces [] sp V ++ tail :=
  prepend_append (Nat.beq (finishFailures p.D (Nat.sub nx p.K) p.wt sp V) 0)
    (fun t => start p P M V (revApp kr rest) nx (Nat.add plen (Nat.mul 32 path) :: faces) :: t)
    (fun _ => rfl) tail

private theorem finish_append {p P M V plen path seen kr rest nx faces} (tail : List PS) :
    finish p P M V plen path seen kr rest nx faces tail =
      finish p P M V plen path seen kr rest nx faces [] ++ tail := finish2_append tail

private theorem closeNew_append {p B H L rest path plen u lo fr frH frn kr nx seen faces w P M V}
    (tail : List PS) : closeNew2 p B H L rest path plen u lo fr frH frn kr nx seen faces w tail P M V =
      closeNew2 p B H L rest path plen u lo fr frH frn kr nx seen faces w [] P M V ++ tail := by
  unfold closeNew2
  exact prepend_append _ _ (fun t => finish_append t) tail

private theorem open_children (p : Par) (q : PS) (h : q.L ≠ 0) :
    kidsX p q = kidsF p q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.u q.sa q.lo q.fr q.frH
        q.frn q.kr q.nx q.seen q.seenN q.faces := by
  obtain ⟨P,M,V,B,H,L,rest,path,l,u,sa,lo,fr,frH,frn,kr,nx,seen,seenN,faces⟩ := q
  have hs : Nat.beq L 0 = false := beq_eq_false_iff_ne.mpr h
  simp only [kidsX, hs]

private theorem close_branch (p : Par) (q child : PS) (base br : Nat) (hp : 3 ≤ q.plen)
    (h : ∀ t, child ∈ closeN p q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.u q.sa q.lo q.fr q.frH
      q.frn q.kr q.nx q.seen q.faces base br t (closingVertex p q) (closingSheet p q)) :
    child ∈ kidsN2 p q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.u q.sa q.lo q.fr q.frH q.frn
        q.kr q.nx q.seen q.seenN q.faces base br := by
  unfold kidsN2
  rw [Nat.ble_eq.mpr hp]
  exact h _

theorem mem_kidsX_of_close_existing (p : Par) (q child : PS) (hp : 3 ≤ q.plen)
    (hfr : q.frn = 0) (hend : q.lo + 1 = q.L) (hchild : child ∈ closeExisting p q []) :
    child ∈ kidsX p q := by
  have finish_mem (tail : List PS) : child ∈ closeExisting p q tail := by
    unfold closeExisting at hchild ⊢
    rw [finish_append]
    exact List.mem_append_left _ hchild
  have he : Nat.beq (Nat.add q.frn (Nat.sub (Nat.sub q.L 1) q.lo)) 0 = true :=
    beq_iff_eq.mpr (show q.frn + (q.L-1-q.lo) = 0 by omega)
  rw [open_children p q (by omega)]
  unfold kidsF
  apply mem_branch
  · apply close_branch p q _ _ _ hp
    intro tail
    rw [closeN, he]
    exact finish_mem _
  · unfold kidsU
    rw [show Nat.beq (Nat.add (Nat.sub 3 q.plen) (Nat.add q.frn (Nat.sub (Nat.sub q.L 1) q.lo))) 0 = true from
      beq_iff_eq.mpr (show 3-q.plen + (q.frn + (q.L-1-q.lo)) = 0 by omega)]
    exact finish_mem _

private theorem masked_bit_zero {word i : Nat} (h : word.testBit i = false) :
    Nat.land (Nat.shiftRight word i) 1 = 0 := by
  change (word >>> i) &&& (2^1-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.mod_two_eq_zero_iff_testBit_zero.mpr
  simpa only [Nat.testBit_shiftRight, Nat.add_zero] using h

theorem mem_kidsX_of_close_across (p : Par) (q child : PS) (hL : q.L ≠ 0) (hp : 3 ≤ q.plen)
    (hdeg : ((q.V >>> (16 * q.u)) &&& 15) < p.D) (hgap : 0 < q.frn ∨ q.lo + 1 < q.L)
    (hbase : (blockedTargets p q).testBit (closingVertex p q) = false)
    (hwalk : (blockedByWalk p q).testBit (16 * closingSheet p q + closingVertex p q) = false)
    (hchild : child ∈ closeAcross p q []) : child ∈ kidsX p q := by
  rw [open_children p q hL]
  unfold kidsF
  rw [show Nat.beq (Nat.land (Nat.shiftRight q.V (Nat.mul 16 q.u)) 15) p.D = false from
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hdeg)]
  apply close_branch p q child (blockedTargets p q) (blockedByWalk p q) hp
  intro tail
  have walk_clear : Nat.land (Nat.shiftRight (blockedByWalk p q)
      (Nat.add (Nat.mul 16 (closingSheet p q)) (closingVertex p q))) 1 = 0 := masked_bit_zero hwalk
  unfold closeN
  rw [show Nat.beq (Nat.add q.frn (Nat.sub (Nat.sub q.L 1) q.lo)) 0 = false from
      beq_eq_false_iff_ne.mpr (show q.frn + (q.L-1-q.lo) ≠ 0 by omega),
    masked_bit_zero hbase, walk_clear]
  change child ∈ closeAcross p q tail
  unfold closeAcross at hchild ⊢
  rw [closeNew_append]
  exact List.mem_append_left _ hchild

end LinePackings.Census.PackedDiskBridge
