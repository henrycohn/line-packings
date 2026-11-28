module

public import LinePackings.Census.PackedDisk.Kernel

/-!
# The census of signed contact maps: soundness of the search with groups

The tree of the search has the path states as nodes; the children of a node are `kidsX`. `Good par tab ps`
states that every leaf below `ps` passes its test with some hint, and `GoodAt par tab addr` is the same for the
path state at an address.

* `groupOk_sound`: a group that the kernel accepts shows that the children in its mask are good.
* `good_split`: if a group at an address is accepted and the other children are good, then the address is good.

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- `c` lies below `a` in the tree of the search, or is `a`. -/
inductive Reach (par : Par) : PS → PS → Prop where
  | refl (a : PS) : Reach par a a
  | step {a b c : PS} (h : b ∈ kidsX par a) (r : Reach par b c) : Reach par a c

/-- A leaf passes its test with some hint. -/
def LeafGood (par : Par) (tab : List Nat) (ps : PS) : Prop :=
  ∃ h, leafOk tab par.K ps.nx ps.faces h = true

/-- Every leaf of the search below `ps` passes its test with some hint. -/
def Good (par : Par) (tab : List Nat) (ps : PS) : Prop :=
  ∀ l, Reach par ps l → l.L = 0 → LeafGood par tab l

/-- Every leaf of the search below the address passes its test with some hint. -/
def GoodAt (par : Par) (tab : List Nat) (addr : List Nat) : Prop :=
  ∀ ps, stateAt par addr = some ps → Good par tab ps

/-- The children outside the mask of a group are good: the condition for the child `j` and for all smaller
numbers, for `j < n`. -/
def Rest (par : Par) (tab : List Nat) (addr : List Nat) (mask : Nat) : Nat → Prop :=
  Nat.rec (motive := fun _ => Prop) True
    (fun j ih => Bool.rec (motive := fun _ => Prop) (GoodAt par tab (j :: addr)) True
      (Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1) ∧ ih)

/-! ## Lists -/

theorem nthO_eq (l : List PS) (i : Nat) : nthO l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem lenK_eq (l : List PS) : lenK l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem foldK_cons (g : PS → List Nat → List Nat) (k : PS) (ks : List PS) (hs : List Nat) :
    foldK g (k :: ks) hs = foldK g ks (g k hs) := rfl

theorem foldK_nil (g : PS → List Nat → List Nat) (hg : ∀ k, g k [] = []) (ks : List PS) : foldK g ks [] = [] := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [foldK_cons, hg, ih]

theorem foldK_good (g : PS → List Nat → List Nat) (hg : ∀ k, g k [] = []) (ks : List PS) (hs : List Nat)
    (h : foldK g ks hs ≠ []) : ∀ k ∈ ks, ∃ h', g k h' ≠ [] := by
  induction ks generalizing hs with
  | nil => intro k hk; cases hk
  | cons k ks ih =>
    rw [foldK_cons] at h
    intro k' hk'
    cases hk' with
    | head => exact ⟨hs, fun e => h (by rw [e, foldK_nil g hg])⟩
    | tail _ hm => exact ih (g k hs) h k' hm

theorem foldMask_cons (g : PS → List Nat → List Nat) (mask : Nat) (k : PS) (ks : List PS) (i : Nat) (hs : List Nat) :
    foldMask g mask (k :: ks) i hs = foldMask g mask ks (Nat.succ i)
      (Bool.rec (motive := fun _ => List Nat) hs (g k hs) (Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1)) := rfl

theorem foldMask_nil (g : PS → List Nat → List Nat) (hg : ∀ k, g k [] = []) (mask : Nat) (ks : List PS) (i : Nat) :
    foldMask g mask ks i [] = [] := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    rw [foldMask_cons]
    cases hb : Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 with
    | false => exact ih _
    | true => show foldMask g mask ks (Nat.succ i) (g k []) = []; rw [hg]; exact ih _

theorem foldMask_good (g : PS → List Nat → List Nat) (hg : ∀ k, g k [] = []) (mask : Nat) (ks : List PS) (i : Nat)
    (hs : List Nat) (h : foldMask g mask ks i hs ≠ []) :
    ∀ j k, ks[j]? = some k → Nat.beq (Nat.land (Nat.shiftRight mask (i + j)) 1) 1 = true → ∃ h', g k h' ≠ [] := by
  induction ks generalizing i hs with
  | nil => intro j k hk; cases hk
  | cons k0 ks ih =>
    rw [foldMask_cons] at h
    intro j k hk hb
    cases j with
    | zero =>
      have e : k0 = k := by simpa using hk
      subst e
      have hb' : Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 = true := by simpa using hb
      rw [hb'] at h
      exact ⟨hs, fun e => h (by show foldMask g mask ks (Nat.succ i) (g k0 hs) = []; rw [e, foldMask_nil g hg])⟩
    | succ j' =>
      have hk' : ks[j']? = some k := by simpa using hk
      have hb' : Nat.beq (Nat.land (Nat.shiftRight mask (Nat.succ i + j')) 1) 1 = true := by
        have : i + (j' + 1) = Nat.succ i + j' := by omega
        rw [← this]; exact hb
      exact ih (Nat.succ i) _ h j' k hk' hb'

/-! ## The tree -/

theorem kidsX_leaf (par : Par) (ps : PS) (h : ps.L = 0) : kidsX par ps = [] := by
  cases ps with
  | mk P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces =>
    have h' : L = 0 := h
    subst h'
    rfl

theorem reach_leaf (par : Par) (ps l : PS) (h : ps.L = 0) (r : Reach par ps l) : l = ps := by
  cases r with
  | refl => rfl
  | step hk _ => rw [kidsX_leaf par ps h] at hk; cases hk

theorem good_of_kids (par : Par) (tab : List Nat) (ps : PS) (hL : ps.L ≠ 0)
    (h : ∀ k ∈ kidsX par ps, Good par tab k) : Good par tab ps := by
  intro l r hl
  cases r with
  | refl => exact absurd hl hL
  | step hk r' => exact h _ hk l r' hl

theorem leafStep_nil (tab : List Nat) (K nx : Nat) (faces : List Nat) : leafStep tab K nx faces [] = [] := rfl

theorem leafStep_good (tab : List Nat) (K nx : Nat) (faces hs : List Nat) (h : leafStep tab K nx faces hs ≠ []) :
    ∃ x, leafOk tab K nx faces x = true := by
  cases hs with
  | nil => exact absurd rfl h
  | cons x xs =>
    cases hb : leafOk tab K nx faces x with
    | true => exact ⟨x, hb⟩
    | false =>
      exfalso; apply h
      show Bool.rec (motive := fun _ => List Nat) [] xs (leafOk tab K nx faces x) = []
      rw [hb]

theorem fullOk_succ (par : Par) (tab : List Nat) (f : Nat) (P M V B H L : Nat) (rest : List Nat)
    (path plen u sa lo fr frH frn : Nat) (kr : List Nat) (nx seen seenN : Nat) (faces hs : List Nat) :
    fullOk par tab (Nat.succ f) ⟨P, M, V, B, H, L, rest, path, plen, u, sa, lo, fr, frH, frn, kr, nx, seen, seenN, faces⟩ hs =
      Bool.rec (motive := fun _ => List Nat)
        (foldK (fullOk par tab f)
          (kidsF par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces) hs)
        (leafStep tab par.K nx faces hs) (Nat.beq L 0) := rfl

theorem kidsX_mk (par : Par) (P M V B H L : Nat) (rest : List Nat)
    (path plen u sa lo fr frH frn : Nat) (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) :
    kidsX par ⟨P, M, V, B, H, L, rest, path, plen, u, sa, lo, fr, frH, frn, kr, nx, seen, seenN, faces⟩ =
      Bool.rec (motive := fun _ => List PS)
        (kidsF par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces) [] (Nat.beq L 0) := rfl

theorem fullOk_nil (par : Par) (tab : List Nat) (f : Nat) : ∀ ps, fullOk par tab f ps [] = [] := by
  induction f with
  | zero => intro ps; rfl
  | succ f ih =>
    intro ps
    cases ps with
    | mk P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces =>
      rw [fullOk_succ]
      cases Nat.beq L 0 with
      | true => rfl
      | false => exact foldK_nil _ ih _

/-- If the search below a path state leaves hints, then every leaf below it passes its test. -/
theorem fullOk_good (par : Par) (tab : List Nat) (f : Nat) :
    ∀ ps hs, fullOk par tab f ps hs ≠ [] → Good par tab ps := by
  induction f with
  | zero => intro ps hs h; exact absurd rfl h
  | succ f ih =>
    intro ps hs h
    cases ps with
    | mk P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces =>
      rw [fullOk_succ] at h
      cases hb : Nat.beq L 0 with
      | true =>
        rw [hb] at h
        have hL : L = 0 := Nat.eq_of_beq_eq_true hb
        intro l r _
        have e := reach_leaf par _ l hL r
        subst e
        exact leafStep_good tab par.K nx faces hs h
      | false =>
        rw [hb] at h
        have hL : L ≠ 0 := fun e => by rw [e] at hb; cases hb
        apply good_of_kids par tab _ hL
        intro k hk
        rw [kidsX_mk, hb] at hk
        obtain ⟨h', hh'⟩ := foldK_good _ (fullOk_nil par tab f) _ hs h k hk
        exact ih k h' hh'

theorem isEnd_ne_nil (l : List Nat) (h : isEnd l = true) : l ≠ [] := by
  intro e; rw [e] at h; cases h

/-- **Soundness of the test of a group.** -/
theorem groupOk_sound (par : Par) (tab : List Nat) (fuel : Nat) (addr : List Nat) (n mask : Nat) (hints : List Nat)
    (h : groupOk par tab fuel addr n mask hints = true) :
    ∃ ps, stateAt par addr = some ps ∧ 1 ≤ n ∧ (kidsX par ps).length = n ∧
      ∀ j k, (kidsX par ps)[j]? = some k → Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1 = true →
        Good par tab k := by
  unfold groupOk at h
  cases hs : stateAt par addr with
  | none => rw [hs] at h; cases h
  | some ps =>
    rw [hs] at h
    have h1 : Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (isEnd (foldMask (fullOk par tab fuel) mask (kidsX par ps) 0 hints))
          (Nat.beq (lenK (kidsX par ps)) n)) (Nat.ble 1 n) = true := h
    cases hn : Nat.ble 1 n with
    | false => rw [hn] at h1; cases h1
    | true =>
      rw [hn] at h1
      cases hl : Nat.beq (lenK (kidsX par ps)) n with
      | false => rw [hl] at h1; cases h1
      | true =>
        rw [hl] at h1
        refine ⟨ps, rfl, Nat.le_of_ble_eq_true hn, ?_, ?_⟩
        · rw [← lenK_eq]; exact Nat.eq_of_beq_eq_true hl
        · intro j k hk hb
          have hne := isEnd_ne_nil _ h1
          obtain ⟨h', hh'⟩ := foldMask_good _ (fullOk_nil par tab fuel) mask _ 0 hints hne j k hk
            (by rw [Nat.zero_add]; exact hb)
          exact fullOk_good par tab fuel k h' hh'

theorem rest_get (par : Par) (tab : List Nat) (addr : List Nat) (mask : Nat) (n : Nat) (h : Rest par tab addr mask n) :
    ∀ j, j < n → Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1 = false → GoodAt par tab (j :: addr) := by
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    have h' : Bool.rec (motive := fun _ => Prop) (GoodAt par tab (m :: addr)) True
        (Nat.beq (Nat.land (Nat.shiftRight mask m) 1) 1) ∧ Rest par tab addr mask m := h
    intro j hj hb
    cases Nat.lt_succ_iff_lt_or_eq.mp hj with
    | inl hlt => exact ih h'.2 j hlt hb
    | inr heq =>
      subst heq
      have h1 := h'.1
      rw [hb] at h1
      exact h1

theorem stateAt_cons (par : Par) (i : Nat) (addr : List Nat) (ps : PS) (h : stateAt par addr = some ps) :
    stateAt par (i :: addr) = (kidsX par ps)[i]? := by
  have e : stateAt par (i :: addr) =
      Option.rec (motive := fun _ => Option PS) none (fun ps => nthO (kidsX par ps) i) (stateAt par addr) := rfl
  rw [e, h]
  exact nthO_eq _ _

/-- **A split node.** If a group at an address is accepted and the children outside its mask are good, then
every leaf below the address passes its test. -/
theorem good_split (par : Par) (tab : List Nat) (fuel : Nat) (addr : List Nat) (n mask : Nat)
    (hg : ∃ hints, groupOk par tab fuel addr n mask hints = true) (hr : Rest par tab addr mask n) :
    GoodAt par tab addr := by
  obtain ⟨hints, hg⟩ := hg
  obtain ⟨ps, hps, hn, hlen, hmask⟩ := groupOk_sound par tab fuel addr n mask hints hg
  intro ps' hps'
  have e : ps' = ps := by rw [hps] at hps'; exact (Option.some.inj hps').symm
  subst e
  have hL : ps'.L ≠ 0 := by
    intro e
    rw [kidsX_leaf par ps' e] at hlen
    have : n = 0 := hlen.symm
    omega
  apply good_of_kids par tab ps' hL
  intro k hk
  obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hk
  have hk' : (kidsX par ps')[j]? = some k := by rw [List.getElem?_eq_getElem hj, hjk]
  cases hb : Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1 with
  | true => exact hmask j k hk' hb
  | false =>
    have hga := rest_get par tab addr mask n hr j (by rw [← hlen]; exact hj) hb
    exact hga k (by rw [stateAt_cons par j addr ps' hps]; exact hk')

/-- The address of the first state. -/
theorem good_root (par : Par) (tab : List Nat) (h : GoodAt par tab []) : Good par tab (root par) := h _ rfl

end LinePackings.Census.PackedDisk
