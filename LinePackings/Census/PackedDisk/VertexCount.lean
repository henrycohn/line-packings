module

public import LinePackings.Census.PackedDisk.Sound

/-! # Vertex counts along a packed disk search

Closing a face or visiting a boundary vertex preserves the next fresh label.
Introducing a vertex increases it by one and checks the order limit.
-/

public section

namespace LinePackings.Census.PackedDisk

private abbrev Counts (p : Nat → Prop) (xs : List PS) : Prop := ∀ s ∈ xs, p s.nx

private theorem nilCounts (p : Nat → Prop) : Counts p [] := by
  intro _ h
  cases h

private theorem consCounts {p : Nat → Prop} {s : PS} {xs : List PS}
    (hs : p s.nx) (ht : Counts p xs) : Counts p (s :: xs) := by
  intro _ h
  rcases List.mem_cons.mp h with rfl | h
  · exact hs
  · exact ht _ h

private theorem switchCounts {p : Nat → Prop} {xs ys : List PS} {b : Bool}
    (hx : Counts p xs) (hy : Counts p ys) : Counts p (Bool.rec xs ys b) := by
  cases b <;> assumption

private theorem prependCounts {p : Nat → Prop} {xs : List PS} {f : List PS → List PS} {b : Bool}
    (hf : ∀ ys, Counts p ys → Counts p (f ys)) (hx : Counts p xs) :
    Counts p (Bool.rec (motive := fun _ => List PS → List PS) (fun ys => ys) f b xs) := by
  cases b
  · exact hx
  · exact hf _ hx

variable {par : Par} {P M V B H L path plen u sa lo fr frH frn nx seen seenN w0 s0 base BR : Nat}
  {rest kr faces : List Nat} {tail : List PS} {p : Nat → Prop}

private theorem start_count (par : Par) (P M V : Nat) (regions : List Nat) (nx : Nat) (faces : List Nat) :
    (start par P M V regions nx faces).nx = nx := by
  cases regions <;> rfl

private theorem optionalCounts (test : Bool) (child : PS) (tail : List PS)
    (hc : p child.nx) (ht : Counts p tail) :
    Counts p (Bool.rec (motive := fun _ => List PS) tail (child :: tail) test) := by
  cases test
  · exact ht
  · exact consCounts hc ht

private theorem finish2_counts {sp V2 : Nat} (hn : p nx) (ht : Counts p tail) :
    Counts p (finish2 par P M plen path kr rest nx faces tail sp V2) :=
  optionalCounts (Nat.beq (finishFailures par.D (Nat.sub nx par.K) par.wt sp V2) 0)
    (start par P M V2 (revApp kr rest) nx (Nat.add plen (Nat.mul 32 path) :: faces)) tail
    ((congrArg p (start_count ..)).mpr hn) ht

private theorem finish_counts (hn : p nx) (ht : Counts p tail) :
    Counts p (finish par P M V plen path seen kr rest nx faces tail) :=
  finish2_counts hn ht

private theorem reuse_counts {v : Nat} (hn : p nx) (ht : Counts p tail) :
    Counts p (reuseNext par P M V B H L rest path plen lo frn kr nx seen seenN faces tail v) :=
  switchCounts ht (consCounts hn ht)

private theorem close_counts (hn : p nx) (ht : Counts p tail) :
    Counts p (closeN par P M V B H L rest path plen u sa lo fr frH frn kr nx seen faces base BR tail w0 s0) := by
  unfold closeN closeNew2
  exact switchCounts (switchCounts ht (switchCounts ht (switchCounts ht (finish_counts hn ht))))
    (finish_counts hn ht)

private theorem candidate_counts {j v : Nat} (hn : p nx) (ht : Counts p tail) :
    Counts p (candKid par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces tail j v) :=
  switchCounts ht (consCounts hn ht)

private theorem loop_counts (hn : p nx) (ht : Counts p tail) (fuel mask : Nat) :
    Counts p (candLoop par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces tail fuel mask) := by
  induction fuel generalizing mask with
  | zero => exact ht
  | succ fuel ih => exact switchCounts (candidate_counts hn (ih _)) ht

private theorem children_counts (s : PS) (hn : p s.nx)
    (hf : s.nx + 1 ≤ par.lim → p (s.nx + 1)) : Counts p (kidsX par s) := by
  cases s with
  | mk P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces =>
    change p nx at hn
    change nx + 1 ≤ par.lim → p (nx + 1) at hf
    apply switchCounts _ (nilCounts p)
    unfold kidsF
    apply switchCounts
    · unfold kidsN kidsN2
      apply prependCounts (fun ys h => close_counts hn h)
      apply switchCounts _ (nilCounts p)
      apply reuse_counts hn
      unfold candPart
      apply switchCounts
      · apply loop_counts hn
        cases h : Nat.ble (Nat.succ nx) par.lim with
        | false => exact nilCounts p
        | true => exact consCounts (hf (Nat.le_of_ble_eq_true h)) (nilCounts p)
      · cases h : Nat.ble (Nat.succ nx) par.lim with
        | false => exact nilCounts p
        | true => exact consCounts (hf (Nat.le_of_ble_eq_true h)) (nilCounts p)
    · unfold kidsU
      exact switchCounts (reuse_counts hn (nilCounts p)) (finish_counts hn (reuse_counts hn (nilCounts p)))

theorem nx_of_mem_kidsX {par : Par} {s t : PS} (h : t ∈ kidsX par s) :
    t.nx = s.nx ∨ t.nx = s.nx + 1 ∧ t.nx ≤ par.lim :=
  children_counts (p := fun n => n = s.nx ∨ n = s.nx + 1 ∧ n ≤ par.lim) s
    (Or.inl rfl) (fun hn => Or.inr ⟨rfl, hn⟩) t h

theorem Reach.nx_le {par : Par} {s t : PS} (h : Reach par s t) : s.nx ≤ t.nx := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hk _ ih => rcases nx_of_mem_kidsX hk with h | ⟨h, _⟩ <;> omega

theorem Reach.nx_le_limit {par : Par} {s t : PS} (h : Reach par s t) (hs : s.nx ≤ par.lim) :
    t.nx ≤ par.lim := by
  induction h with
  | refl => exact hs
  | step hk _ ih =>
    apply ih
    rcases nx_of_mem_kidsX hk with he | ⟨_, he⟩
    · simpa only [he] using hs
    · exact he

theorem root_nx (par : Par) : (root par).nx = 2 * par.K := rfl

/-- The disk starts with both lifts of a `K`-cycle and cannot allocate more than `N + K` vertices. -/
theorem Reach.core_order_bounds {N K : Nat} {l : PS} (h : Reach (mkPar N K) (root (mkPar N K)) l)
    (hK : K ≤ N) : K ≤ l.nx - K ∧ l.nx - K ≤ N := by
  have lo := h.nx_le
  change 2 * K ≤ l.nx at lo
  have hi := h.nx_le_limit (by change 2 * K ≤ N + K; omega)
  change l.nx ≤ N + K at hi
  omega

end LinePackings.Census.PackedDisk
