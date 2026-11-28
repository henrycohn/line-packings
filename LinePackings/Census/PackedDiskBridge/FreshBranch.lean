module

public import LinePackings.Census.PackedDisk.Kernel

/-! # The fresh-vertex branch of the packed disk recursion

The Boolean search prepends old-vertex and closing branches to its list of
children. Each constructor preserves the existing tail, including the fresh
child whenever the path can grow and an unused name remains.
-/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

theorem mem_branch {a : PS} {xs ys : List PS} (b : Bool) (hx : a ∈ xs) (hy : a ∈ ys) :
    a ∈ Bool.rec (motive := fun _ => List PS) xs ys b := by cases b <;> assumption

-- Naming the failure word keeps all of its row arithmetic folded in this proof.
private theorem mem_finish2_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p P M l path kr rest nx faces sp V} : a ∈ finish2 p P M l path kr rest nx faces t sp V :=
  mem_branch (Nat.beq (finishFailures p.D (Nat.sub nx p.K) p.wt sp V) 0) h
    (List.mem_cons_of_mem (start p P M V (revApp kr rest) nx (Nat.add l (Nat.mul 32 path) :: faces)) h)

theorem mem_finish_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p P M V l path seen kr rest nx faces} : a ∈ finish p P M V l path seen kr rest nx faces t := by
  unfold finish
  exact mem_finish2_tail h

private theorem mem_closeNew_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p B H L rest path l u lo fr frH frn kr nx seen faces w P M V} :
    a ∈ closeNew2 p B H L rest path l u lo fr frH frn kr nx seen faces w t P M V := by
  unfold closeNew2
  exact mem_branch _ h (mem_finish_tail h)

theorem mem_close_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p P M V B H L rest path l u sa lo fr frH frn kr nx seen faces base br w s} :
    a ∈ closeN p P M V B H L rest path l u sa lo fr frH frn kr nx seen faces base br t w s := by
  unfold closeN
  exact mem_branch _ (mem_branch _ h (mem_branch _ h (mem_closeNew_tail h))) (mem_finish_tail h)

private theorem mem_candKid3_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p B H L rest path l u lo fr frH frn kr nx seen seenN faces j v w sv P M V} :
    a ∈ candKid3 p B H L rest path l u lo fr frH frn kr nx seen seenN faces t j v w sv P M V := by
  unfold candKid3
  exact mem_branch _ h (List.mem_cons_of_mem _ h)

private theorem mem_candidate_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces j v} :
    a ∈ candKid p P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces t j v := by
  unfold candKid candKid2
  exact mem_candKid3_tail h

private theorem mem_loop_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces} (fuel mask : Nat) :
    a ∈ candLoop p P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces t fuel mask := by
  induction fuel generalizing mask with
  | zero => exact h
  | succ n ih => exact mem_branch _ (mem_candidate_tail (ih _)) h

private theorem mem_candidates_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces br mask} :
    a ∈ candPart p P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces br t mask := by
  unfold candPart
  exact mem_branch _ (mem_loop_tail h _ _) h

theorem mem_reuse_tail {a : PS} {t : List PS} (h : a ∈ t)
    {p P M V B H L rest path l lo frn kr nx seen seenN faces v} :
    a ∈ reuseNext p P M V B H L rest path l lo frn kr nx seen seenN faces t v := by
  unfold reuseNext
  exact mem_branch _ h (List.mem_cons_of_mem _ h)

/-- The child on the next unused disk label. -/
noncomputable def freshChild (p : Par) (q : PS) : PS :=
  freshKid q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.u q.sa q.lo q.fr q.frH q.frn
    q.kr q.nx q.seen q.seenN q.faces (q.nx-p.K)

/-- The literal enumeration includes the fresh child at every nonterminal
path state below its degree, length and vertex caps. -/
theorem freshChild_mem_kidsX (p : Par) (q : PS) (hL : q.L ≠ 0)
    (hd : ((q.V >>> (16*q.u)) &&& 15) < p.D) (hl : q.plen < p.F) (hn : q.nx < p.lim) :
    freshChild p q ∈ kidsX p q := by
  obtain ⟨P,M,V,B,H,L,rest,path,l,u,sa,lo,fr,frH,frn,kr,nx,seen,seenN,faces⟩ := q
  dsimp only at hL hd hl hn
  have hstop : Nat.beq L 0 = false := beq_eq_false_iff_ne.mpr hL
  have hfull : Nat.beq (Nat.land (Nat.shiftRight V (Nat.mul 16 u)) 15) p.D = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hd)
  have hlength : Nat.beq l p.F = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hl)
  have hspace : Nat.ble (nx+1) p.lim = true := Nat.ble_eq.mpr hn
  have inside (base br : Nat) :
      freshKid P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces (nx-p.K) ∈
        kidsN2 p P M V B H L rest path l u sa lo fr frH frn kr nx seen seenN faces base br := by
    simp only [kidsN2, hlength, hspace]
    cases Nat.ble 3 l
    · exact mem_reuse_tail (mem_candidates_tail List.mem_cons_self)
    · exact mem_close_tail (mem_reuse_tail (mem_candidates_tail List.mem_cons_self))
  simp only [kidsX, freshChild, kidsF, hstop, hfull, kidsN]
  exact inside _ _

end LinePackings.Census.PackedDiskBridge
