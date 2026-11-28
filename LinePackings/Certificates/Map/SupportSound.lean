module

public import LinePackings.Certificates.Map.OrientSound
public import LinePackings.Certificates.Map.SupportStatement

/-!
# The rule of the stress supports: soundness of the test

`supportB_true`: if the kernel accepts a hint for a map, the map has the property `Support`.

* A class of the hint is a number whose bits below `288` are the darts of a list without repetition, all joined
  to one dart (`joinC_sound`, `IsClass`). The classes are disjoint and contain all darts (`coverGo_sound`).
* The binary recursion over the classes passes the test of a record for the union of every part of the list of
  the classes (`unionsGo_sound`).
* A closed set of darts that meets a class contains it (`closed_joined`). Hence a nonempty closed set is the
  union of the classes that it meets (`exists_met`, by the excluded middle), and the record of this union yields
  `Single`, `Pair` or `Bound` (`leafB_true`).

The file uses no library beyond the core of Lean.
-/

set_option exponentiation.threshold 1024

public section

namespace LinePackings.Certificates.Map

/-! ## Bits -/

theorem ne_zero_of_testBit {x i : Nat} (h : x.testBit i = true) : x ≠ 0 := by
  intro h0
  rw [h0, Nat.zero_testBit] at h
  exact ff h

theorem or_shl_testBit (a j i : Nat) : (a ||| (1 <<< j)).testBit i = true ↔ (a.testBit i = true ∨ j = i) := by
  rw [Nat.testBit_or, one_shl_testBit, Bool.or_eq_true, decide_eq_true_eq]

theorem zero_bits (i : Nat) : (0 : Nat).testBit i = true ↔ i ∈ ([] : List Nat) := by
  rw [Nat.zero_testBit]
  exact ⟨fun h => ff h, fun h => by cases h⟩

/-- The bits of the field of a vertex in a set of darts. -/
theorem vfield_testBit (V v w : Nat) :
    ((V >>> (24 * v)) % 2 ^ 24).testBit w = true ↔ (w < 24 ∧ V.testBit (24 * v + w) = true) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]

theorem vmask_bit {t v w : Nat} (hv : v < 12) (h : (vmask t v).testBit w = true) : Dart t (24 * v + w) := by
  have e : vmask t v = (t >>> (1440 + 24 * v)) % 2 ^ 24 := rfl
  have h' := h
  rw [e, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact (vmask_testBit hv h'.1).mp h

theorem rev_rev {i : Nat} (h : i < 288) : rev (rev i) = i := by
  show 24 * ((24 * (i % 24 / 2) + 2 * (i / 24) + i % 2) % 24 / 2)
    + 2 * ((24 * (i % 24 / 2) + 2 * (i / 24) + i % 2) / 24) + (24 * (i % 24 / 2) + 2 * (i / 24) + i % 2) % 2 = i
  omega

theorem digits_length (w : Nat) : ∀ (k n : Nat), (digits w k n).length = k := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    show (List.cons (Nat.land n (Nat.sub (Nat.shiftLeft 1 w) 1)) (digits w k (Nat.shiftRight n w))).length = k + 1
    rw [List.length_cons, ih]

theorem foldl_or_testBit (T : List Nat) : ∀ (U i : Nat),
    (T.foldl (fun a c => a ||| c) U).testBit i = true ↔ (U.testBit i = true ∨ ∃ C ∈ T, C.testBit i = true) := by
  induction T with
  | nil =>
    intro U i
    constructor
    · intro h; exact Or.inl h
    · intro h
      rcases h with h | ⟨C, hC, _⟩
      · exact h
      · cases hC
  | cons D T ih =>
    intro U i
    show (T.foldl (fun a c => a ||| c) (U ||| D)).testBit i = true ↔ _
    rw [ih, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · intro h
      rcases h with (h | h) | ⟨C, hC, hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨D, List.mem_cons_self, h⟩
      · exact Or.inr ⟨C, List.mem_cons_of_mem D hC, hb⟩
    · intro h
      rcases h with h | ⟨C, hC, hb⟩
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hC with e | e
        · rw [e] at hb; exact Or.inl (Or.inr hb)
        · exact Or.inr ⟨C, e, hb⟩

/-! ## Classes -/

/-- The number `C` holds a class with `k` darts: its bits below `288` are the entries of a list without
repetition of darts that are joined to one dart, and every bit `288 + v` belongs to a vertex of one of them. -/
def IsClass (t C k : Nat) : Prop :=
  ∃ (r : Nat) (l : List Nat), Dart t r ∧ l.Nodup ∧ (∀ i, i < 288 → (C.testBit i = true ↔ i ∈ l)) ∧
    (∀ i ∈ l, Dart t i ∧ Joined t r i) ∧ (∀ v, C.testBit (288 + v) = true → ∃ i ∈ l, i / 24 = v) ∧
    l.length = k

theorem joinGo_sound {t trip r : Nat} {cs : List Nat} : ∀ {acc C : Nat} {seen : List Nat},
    joinGo t trip cs acc = C → C ≠ 0 → seen.Nodup →
    (∀ i, i < 288 → (acc.testBit i = true ↔ i ∈ seen)) → (∀ i ∈ seen, Dart t i ∧ Joined t r i) →
    (∀ v, acc.testBit (288 + v) = true → ∃ i ∈ seen, i / 24 = v) →
    ∃ l : List Nat, l.Nodup ∧ (∀ i, i < 288 → (C.testBit i = true ↔ i ∈ l)) ∧
      (∀ i ∈ l, Dart t i ∧ Joined t r i) ∧ (∀ v, C.testBit (288 + v) = true → ∃ i ∈ l, i / 24 = v) ∧
      l.length = seen.length + cs.length := by
  induction cs with
  | nil =>
    intro acc C seen h hC hn hb hj hv
    have e : acc = C := h
    rw [← e]
    exact ⟨seen, hn, hb, hj, hv, rfl⟩
  | cons c cs ih =>
    intro acc C seen h hC hn hb hj hv
    have h' : Bool.rec (motive := fun _ => Nat) 0
        (joinGo t trip cs (acc ||| ((1 <<< (c % 288)) ||| (1 <<< (288 + c % 288 / 24)))))
        (band (Nat.ble (Nat.add (Nat.div c 288) 1) 288) (band (tb acc (Nat.div c 288))
          (band (bnot (tb acc (Nat.mod c 288))) (adjB t trip (Nat.div c 288) (Nat.mod c 288))))) = C := h
    cases hg : band (Nat.ble (Nat.add (Nat.div c 288) 1) 288) (band (tb acc (Nat.div c 288))
        (band (bnot (tb acc (Nat.mod c 288))) (adjB t trip (Nat.div c 288) (Nat.mod c 288)))) with
    | false =>
      rw [hg] at h'
      have h0 : (0 : Nat) = C := h'
      exact absurd h0.symm hC
    | true =>
      rw [hg] at h'
      have h1 : joinGo t trip cs (acc ||| ((1 <<< (c % 288)) ||| (1 <<< (288 + c % 288 / 24)))) = C := h'
      have g1 := band_true hg
      have g2 := band_true g1.2
      have g3 := band_true g2.2
      have hp288 : c / 288 < 288 := Nat.le_of_ble_eq_true g1.1
      have hj288 : c % 288 < 288 := Nat.mod_lt c (by decide)
      have hp : c / 288 ∈ seen := (hb _ hp288).mp ((tb_iff _ _).mp g2.1)
      have hnew : c % 288 ∉ seen := by
        intro hm
        have hbit : tb acc (c % 288) = true := (tb_iff _ _).mpr ((hb _ hj288).mpr hm)
        have hf : tb acc (c % 288) = false := bnot_true g3.1
        rw [hbit] at hf
        exact ff hf.symm
      have hadj := adjB_true g3.2
      have hb' : ∀ i, i < 288 → ((acc ||| ((1 <<< (c % 288)) ||| (1 <<< (288 + c % 288 / 24)))).testBit i = true ↔
          i ∈ (c % 288) :: seen) := by
        intro i hi
        rw [Nat.testBit_or, Nat.testBit_or, one_shl_testBit, one_shl_testBit, Bool.or_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, hb i hi, List.mem_cons]
        constructor
        · intro h
          rcases h with h | h | h
          · exact Or.inr h
          · exact Or.inl h.symm
          · omega
        · intro h
          rcases h with h | h
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inl h
      have hv' : ∀ v, (acc ||| ((1 <<< (c % 288)) ||| (1 <<< (288 + c % 288 / 24)))).testBit (288 + v) = true →
          ∃ i ∈ (c % 288) :: seen, i / 24 = v := by
        intro v h
        rw [Nat.testBit_or, Nat.testBit_or, one_shl_testBit, one_shl_testBit, Bool.or_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, decide_eq_true_eq] at h
        rcases h with h | h | h
        · obtain ⟨i, hi, e⟩ := hv v h
          exact ⟨i, List.mem_cons_of_mem _ hi, e⟩
        · omega
        · exact ⟨c % 288, List.mem_cons_self, by omega⟩
      have hj' : ∀ i ∈ (c % 288) :: seen, Dart t i ∧ Joined t r i := by
        intro i hi
        rcases List.mem_cons.mp hi with e | e
        · rw [e]; exact ⟨hadj.1, Joined.step (hj _ hp).2 hadj⟩
        · exact hj i e
      obtain ⟨l, l1, l2, l3, l4, l5⟩ := ih h1 hC (List.nodup_cons.mpr ⟨hnew, hn⟩) hb' hj' hv'
      refine ⟨l, l1, l2, l3, l4, ?_⟩
      rw [l5]
      show (seen.length + 1) + cs.length = seen.length + (cs.length + 1)
      omega

theorem joinC_sound {t trip : Nat} {cs : List Nat} {C : Nat} (h : joinC t trip cs = C) (hC : C ≠ 0) :
    IsClass t C cs.length := by
  cases cs with
  | nil =>
    have h0 : (0 : Nat) = C := h
    exact absurd h0.symm hC
  | cons r cs =>
    have h' : Bool.rec (motive := fun _ => Nat) 0
        (joinGo t trip cs ((1 <<< r) ||| (1 <<< (288 + r / 24)))) (dartB t r) = C := h
    cases hdr : dartB t r with
    | false =>
      rw [hdr] at h'
      have h0 : (0 : Nat) = C := h'
      exact absurd h0.symm hC
    | true =>
      rw [hdr] at h'
      have h1 : joinGo t trip cs ((1 <<< r) ||| (1 <<< (288 + r / 24))) = C := h'
      have hr288 : r < 288 := (dart_iff.mp hdr).1
      have hb : ∀ i, i < 288 → (((1 <<< r) ||| (1 <<< (288 + r / 24))).testBit i = true ↔ i ∈ [r]) := by
        intro i hi
        rw [Nat.testBit_or, one_shl_testBit, one_shl_testBit, Bool.or_eq_true, decide_eq_true_eq,
          decide_eq_true_eq, List.mem_singleton]
        constructor
        · intro h
          rcases h with h | h
          · exact h.symm
          · omega
        · intro h; exact Or.inl h.symm
      have hv : ∀ v, ((1 <<< r) ||| (1 <<< (288 + r / 24))).testBit (288 + v) = true →
          ∃ i ∈ [r], i / 24 = v := by
        intro v h
        rw [Nat.testBit_or, one_shl_testBit, one_shl_testBit, Bool.or_eq_true, decide_eq_true_eq,
          decide_eq_true_eq] at h
        rcases h with h | h
        · omega
        · exact ⟨r, List.mem_cons_self, by omega⟩
      have hj : ∀ i ∈ [r], Dart t i ∧ Joined t r i := by
        intro i hi
        rw [List.mem_singleton.mp hi]; exact ⟨hdr, Joined.root⟩
      obtain ⟨l, l1, l2, l3, l4, l5⟩ :=
        joinGo_sound h1 hC (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) hb hj hv
      refine ⟨r, l, hdr, l1, l2, l3, l4, ?_⟩
      rw [l5]
      show 1 + cs.length = cs.length + 1
      omega

/-- The numbers of the list hold classes, if they are not `0`, and `nd` is the sum of the numbers of their
darts. -/
inductive Classes (t : Nat) : List Nat → Nat → Prop where
  | nil : Classes t [] 0
  | cons {C : Nat} {cs : List Nat} {n k : Nat} (h : Classes t cs n) (hC : C ≠ 0 → IsClass t C k) :
      Classes t (C :: cs) (k + n)

theorem compsGo_classes (t trip cnt body : Nat) : ∀ (fuel k off : Nat),
    Classes t (compsGo t trip cnt body fuel k off) (cntGo cnt fuel k) := by
  intro fuel
  induction fuel with
  | zero => intro k off; exact Classes.nil
  | succ fuel ih =>
    intro k off
    show Classes t (List.cons (joinC t trip (digits 17 (fld cnt (Nat.mul 10 k) 10) (Nat.shiftRight body off)))
      (compsGo t trip cnt body fuel (Nat.add k 1) (Nat.add off (Nat.mul 17 (fld cnt (Nat.mul 10 k) 10)))))
      (fld cnt (Nat.mul 10 k) 10 + cntGo cnt fuel (Nat.add k 1))
    refine Classes.cons (ih _ _) ?_
    intro hC
    have hc := joinC_sound rfl hC
    rw [digits_length] at hc
    exact hc

/-- The classes are disjoint and contain all darts: the darts are the entries of a list without repetition
whose length is the sum of the numbers of the darts of the classes, and every dart is a bit of a class. -/
theorem coverGo_sound {t : Nat} {comps : List Nat} {nd : Nat} (hcl : Classes t comps nd) :
    ∀ {G : Nat} {seen : List Nat}, coverGo t comps G = true → seen.Nodup →
      (∀ i, G.testBit i = true ↔ i ∈ seen) →
      (∀ C ∈ comps, ∃ k, IsClass t C k) ∧
      ∃ l : List Nat, l.Nodup ∧ (∀ i, Dart t i ↔ i ∈ l) ∧ l.length = seen.length + nd ∧
        (∀ i, Dart t i → i ∈ seen ∨ ∃ C ∈ comps, C.testBit i = true) := by
  induction hcl with
  | nil =>
    intro G seen h hn hb
    have e : G = dmask t := Nat.eq_of_beq_eq_true h
    refine ⟨fun C hC => absurd hC List.not_mem_nil, seen, hn, ?_, rfl, ?_⟩
    · intro i
      rw [← dmask_testBit, ← e]
      exact hb i
    · intro i hi
      have hbit := (dmask_testBit t i).mpr hi
      rw [← e] at hbit
      exact Or.inl ((hb i).mp hbit)
  | @cons C cs n k hcs hC ih =>
    intro G seen h hn hb
    have g1 := band_true (show band (bnot (Nat.beq C 0))
      (band (Nat.beq (Nat.land G (Nat.mod C (Nat.pow 2 288))) 0)
        (coverGo t cs (Nat.lor G (Nat.mod C (Nat.pow 2 288))))) = true from h)
    have g2 := band_true g1.2
    have hne : C ≠ 0 := by
      intro e0
      have hf : Nat.beq C 0 = false := bnot_true g1.1
      rw [e0] at hf
      exact ff hf.symm
    obtain ⟨r, lC, hr, c1, c2, c3, c4, c5⟩ := hC hne
    have e0 : G &&& (C % 2 ^ 288) = 0 := Nat.eq_of_beq_eq_true g2.1
    have hdisj : ∀ a ∈ lC, ∀ b ∈ seen, a ≠ b := by
      intro a ha b hb' hab
      have ha288 := (dart_iff.mp (c3 a ha).1).1
      have ha' : a ∈ seen := by rw [hab]; exact hb'
      have b1 : G.testBit a = true := (hb a).mpr ha'
      have b2 : (C % 2 ^ 288).testBit a = true := by
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨ha288, (c2 a ha288).mpr ha⟩
      have b3 : (G &&& (C % 2 ^ 288)).testBit a = true := by rw [Nat.testBit_and, b1, b2]; rfl
      rw [e0, Nat.zero_testBit] at b3
      exact ff b3
    have hb2 : ∀ i, (G ||| (C % 2 ^ 288)).testBit i = true ↔ i ∈ lC ++ seen := by
      intro i
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, hb i,
        List.mem_append]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl ((c2 i h.1).mp h.2)
      · intro h
        rcases h with h | h
        · have hi288 := (dart_iff.mp (c3 i h).1).1
          exact Or.inr ⟨hi288, (c2 i hi288).mpr h⟩
        · exact Or.inl h
    have hn2 : (lC ++ seen).Nodup := List.pairwise_append.mpr ⟨c1, hn, hdisj⟩
    obtain ⟨hcl2, l, l1, l2, l3, l4⟩ := ih g2.2 hn2 hb2
    refine ⟨?_, l, l1, l2, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with e | e
      · rw [e]; exact ⟨k, r, lC, hr, c1, c2, c3, c4, c5⟩
      · exact hcl2 D e
    · rw [l3, List.length_append, c5]; omega
    · intro i hi
      rcases l4 i hi with h | ⟨D, hD, hbD⟩
      · rcases List.mem_append.mp h with h' | h'
        · have hi288 := (dart_iff.mp hi).1
          exact Or.inr ⟨C, List.mem_cons_self, (c2 i hi288).mpr h'⟩
        · exact Or.inl h'
      · exact Or.inr ⟨D, List.mem_cons_of_mem C hD, hbD⟩

/-! ## Unions of classes -/

/-- The recursion passes the test for the union of every part of the list of the classes. -/
theorem unionsGo_sound {leaf : Nat → Nat → Bool} {comps : List Nat} : ∀ {U I b : Nat},
    unionsGo leaf comps U I b = true → ∀ T : List Nat, T.Sublist comps →
      (T.foldl (fun a c => a ||| c) U) % 2 ^ 288 = 0 ∨
        ∃ I', leaf (T.foldl (fun a c => a ||| c) U) I' = true := by
  induction comps with
  | nil =>
    intro U I b h T hT
    have e : T = [] := List.sublist_nil.mp hT
    rw [e]
    rcases bor_true (show bor (Nat.beq (Nat.mod U (Nat.pow 2 288)) 0) (leaf U I) = true from h) with h1 | h1
    · exact Or.inl (Nat.eq_of_beq_eq_true h1)
    · exact Or.inr ⟨I, h1⟩
  | cons C cs ih =>
    intro U I b h T hT
    have h2 := band_true (show band (unionsGo leaf cs U I (Nat.mul 2 b))
      (unionsGo leaf cs (Nat.lor U C) (Nat.add I b) (Nat.mul 2 b)) = true from h)
    cases hT with
    | cons _ hT' => exact ih h2.1 T hT'
    | cons_cons _ hT' => exact ih h2.2 _ hT'

/-- A closed set contains a dart that is joined to a dart `r` if and only if it contains `r`. -/
theorem closed_joined {t r : Nat} {S : Nat → Prop} (hS : SClosed t S) (hr : Dart t r) :
    ∀ {i : Nat}, Joined t r i → (Dart t i ∧ (S i ↔ S r)) := by
  intro i h
  induction h with
  | root => exact ⟨hr, Iff.rfl⟩
  | @step i j _ a ih =>
    obtain ⟨hi, hiff⟩ := ih
    refine ⟨a.1, ?_⟩
    rcases a.2 with ⟨e, tr⟩ | e
    · constructor
      · intro hj
        exact hiff.mp (hS.2.2 j i hj tr hi e)
      · intro hr'
        have hi' := hiff.mpr hr'
        have tr' : Triv t (i / 24) := by rw [e]; exact tr
        exact hS.2.2 i j hi' tr' a.1 e.symm
    · constructor
      · intro hj
        have hrev := hS.2.1 j hj
        rw [e, rev_rev (dart_iff.mp hi).1] at hrev
        exact hiff.mp hrev
      · intro hr'
        rw [e]; exact hS.2.1 i (hiff.mpr hr')

/-- The classes that a set of darts meets form a part of the list of the classes. -/
theorem exists_met (S : Nat → Prop) : ∀ comps : List Nat, ∃ T : List Nat, T.Sublist comps ∧
    ∀ C, C ∈ comps → (C ∈ T ↔ ∃ i, i < 288 ∧ C.testBit i = true ∧ S i) := by
  intro comps
  induction comps with
  | nil => exact ⟨[], List.Sublist.slnil, fun C hC => absurd hC List.not_mem_nil⟩
  | cons D cs ih =>
    obtain ⟨T, hT, hmet⟩ := ih
    rcases Classical.em (∃ i, i < 288 ∧ D.testBit i = true ∧ S i) with hD | hD
    · refine ⟨D :: T, List.Sublist.cons_cons D hT, ?_⟩
      intro C hC
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with e | e
        · rw [e]; exact hD
        · exact (hmet C (hT.subset e)).mp e
      · intro hm
        rcases List.mem_cons.mp hC with e | e
        · rw [e]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem D ((hmet C e).mpr hm)
    · refine ⟨T, List.Sublist.cons D hT, ?_⟩
      intro C hC
      rcases List.mem_cons.mp hC with e | e
      · rw [e]
        constructor
        · intro hm
          exact absurd ((hmet D (hT.subset hm)).mp hm) hD
        · intro hm; exact absurd hm hD
      · exact hmet C e

/-! ## Records -/

theorem nzB_true {t L m e a b c : Nat}
    (hder : ∀ k, k < m → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (h : nzB L m e a b c = true) : Nz t a b c := by
  have h1 := band_true h
  have he : e < m := Nat.le_of_ble_eq_true h1.1
  have hp : 1 ≤ prem (ent L e) a b c := Nat.le_of_ble_eq_true h1.2
  have hq : prem4 (eA (ent L e)) (eB (ent L e)) (eC (ent L e)) (eS (ent L e)) a b c = prem (ent L e) a b c := rfl
  exact ⟨_, prem4_sound hq hp (hder e he)⟩

theorem nbrB_true {t v u : Nat} (h : nbrB t v u = true) : Nbr t v u := by
  have h1 := band_true h
  have hv : v < 12 := Nat.le_of_ble_eq_true h1.1
  rcases bor_true h1.2 with h2 | h2
  · exact Or.inl (vmask_bit hv ((tb_iff _ _).mp h2))
  · exact Or.inr (vmask_bit hv ((tb_iff _ _).mp h2))

theorem singleB_true {S : Nat → Prop} {V v w : Nat} (hS : ∀ i, S i ↔ (i < 288 ∧ V.testBit i = true))
    (h : singleB V v w = true) : Single S := by
  have h1 := band_true h
  have hv : v < 12 := Nat.le_of_ble_eq_true h1.1
  have e : (V >>> (24 * v)) % 2 ^ 24 = 1 <<< w := Nat.eq_of_beq_eq_true h1.2
  have hbit : ∀ w', (w' < 24 ∧ V.testBit (24 * v + w') = true) ↔ w = w' := by
    intro w'
    rw [← vfield_testBit, e, one_shl_testBit, decide_eq_true_eq]
  have hw := (hbit w).mpr rfl
  have hw24 := hw.1
  refine ⟨24 * v + w, (hS _).mpr ⟨by omega, hw.2⟩, ?_⟩
  intro j hj hjv
  have hj' := (hS j).mp hj
  have e1 : (24 * v + w) / 24 = v := by omega
  rw [e1] at hjv
  have e2 : j = 24 * v + j % 24 := by omega
  have hb : V.testBit (24 * v + j % 24) = true := by rw [← e2]; exact hj'.2
  have e3 := (hbit (j % 24)).mp ⟨Nat.mod_lt j (by decide), hb⟩
  omega

theorem pairB_true {t : Nat} {S : Nat → Prop} {L m V v w1 w2 e : Nat}
    (hS : ∀ i, S i ↔ (i < 288 ∧ V.testBit i = true))
    (hder : ∀ k, k < m → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (h : pairB L m V v w1 w2 e = true) : Pair t S := by
  have h1 := band_true h
  have h2 := band_true h1.2
  have h3 := band_true h2.2
  have h4 := band_true h3.2
  have hv : v < 12 := Nat.le_of_ble_eq_true h1.1
  have h12 : w1 < w2 := Nat.le_of_ble_eq_true h2.1
  have h24 : w2 < 24 := Nat.le_of_ble_eq_true h3.1
  have ef : (V >>> (24 * v)) % 2 ^ 24 = (1 <<< w1) ||| (1 <<< w2) := Nat.eq_of_beq_eq_true h4.1
  have hbit : ∀ w', (w' < 24 ∧ V.testBit (24 * v + w') = true) ↔ (w1 = w' ∨ w2 = w') := by
    intro w'
    rw [← vfield_testBit, ef, Nat.testBit_or, one_shl_testBit, one_shl_testBit, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
  have hw1 := (hbit w1).mpr (Or.inl rfl)
  have hw2 := (hbit w2).mpr (Or.inr rfl)
  have hz : Nz t v (w1 / 2) (w2 / 2) := nzB_true hder h4.2
  have e1 : (24 * v + w1) / 24 = v := by omega
  refine ⟨24 * v + w1, 24 * v + w2, (hS _).mpr ⟨by omega, hw1.2⟩, (hS _).mpr ⟨by omega, hw2.2⟩, by omega,
    by omega, ?_, ?_⟩
  · intro k hk hkv
    have hk' := (hS k).mp hk
    rw [e1] at hkv
    have e2 : k = 24 * v + k % 24 := by omega
    have hb : V.testBit (24 * v + k % 24) = true := by rw [← e2]; exact hk'.2
    rcases (hbit (k % 24)).mp ⟨Nat.mod_lt k (by decide), hb⟩ with e3 | e3
    · left; omega
    · right; omega
  · have e2 : hd (24 * v + w1) = w1 / 2 := by
      show (24 * v + w1) % 24 / 2 = w1 / 2
      omega
    have e3 : hd (24 * v + w2) = w2 / 2 := by
      show (24 * v + w2) % 24 / 2 = w2 / 2
      omega
    rw [e1, e2, e3]; exact hz

theorem forceGo_sound {t L m P : Nat} {S : Nat → Prop} {cont : Nat → Bool}
    (hder : ∀ k, k < m → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k))) :
    ∀ (fuel k F : Nat), forceGo t L m P cont fuel k F = true →
      (∀ v, F.testBit v = true → Forced t S v) →
      ∃ F', (∀ v, F'.testBit v = true → Forced t S v) ∧ cont F' = true := by
  intro fuel
  induction fuel with
  | zero => intro k F h hF; exact ⟨F, hF, h⟩
  | succ fuel ih =>
    intro k F h hF
    have h1 := band_true (show band (forceB t L m F (fld P (Nat.add 3 (Nat.mul 21 k)) 21))
      (forceGo t L m P cont fuel (Nat.add k 1)
        (Nat.lor F (Nat.shiftLeft 1 (fld (fld P (Nat.add 3 (Nat.mul 21 k)) 21) 0 4)))) = true from h)
    generalize fld P (Nat.add 3 (Nat.mul 21 k)) 21 = E at h1
    have f1 := band_true h1.1
    have f2 := band_true f1.2
    have f3 := band_true f2.2
    have f4 := band_true f3.2
    have hv : Forced t S (fld E 0 4) :=
      Forced.step (hF _ ((tb_iff _ _).mp f1.1)) (hF _ ((tb_iff _ _).mp f2.1)) (nbrB_true f3.1)
        (nbrB_true f4.1) (nzB_true hder f4.2)
    refine ih _ _ h1.2 ?_
    intro v hb
    rcases (or_shl_testBit F (fld E 0 4) v).mp hb with h5 | h5
    · exact hF v h5
    · rw [← h5]; exact hv

theorem treeB_sound {t L m F Uk E x : Nat} {S : Nat → Prop} {Ul : List Nat}
    (hder : ∀ k, k < m → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (hF : ∀ v, F.testBit v = true → Forced t S v) (hU : ∀ v, Uk.testBit v = true ↔ v ∈ Ul)
    (h : treeB t L m F Uk E = x + 1) :
    Forced t S (fld E 4 4) ∧ Nbr t (fld E 0 4) (fld E 4 4) ∧ fld E 0 4 ∉ Ul ∧
      (x = 1 ∨ (x = 0 ∧ fld E 8 4 ∈ Ul ∧ Nbr t (fld E 8 4) (fld E 0 4) ∧
        Nz t (fld E 0 4) (fld E 4 4) (fld E 8 4))) := by
  unfold treeB at h
  cases hg : band (tb F (fld E 4 4)) (band (nbrB t (fld E 0 4) (fld E 4 4)) (bnot (tb Uk (fld E 0 4)))) with
  | false =>
    rw [hg] at h
    have h0 : 0 = x + 1 := h
    omega
  | true =>
    rw [hg] at h
    have g1 := band_true hg
    have g2 := band_true g1.2
    have hnot : fld E 0 4 ∉ Ul := by
      intro hm
      have hbit : tb Uk (fld E 0 4) = true := (tb_iff _ _).mpr ((hU _).mpr hm)
      have hf : tb Uk (fld E 0 4) = false := bnot_true g2.2
      rw [hbit] at hf
      exact ff hf.symm
    refine ⟨hF _ ((tb_iff _ _).mp g1.1), nbrB_true g2.1, hnot, ?_⟩
    cases h15 : Nat.beq (fld E 8 4) 15 with
    | true =>
      rw [h15] at h
      have h' : 2 = x + 1 := h
      left; omega
    | false =>
      rw [h15] at h
      cases hc : band (tb Uk (fld E 8 4)) (band (nbrB t (fld E 8 4) (fld E 0 4))
          (nzB L m (fld E 12 9) (fld E 0 4) (fld E 4 4) (fld E 8 4))) with
      | false =>
        rw [hc] at h
        have h0 : 0 = x + 1 := h
        omega
      | true =>
        rw [hc] at h
        have h' : 1 = x + 1 := h
        have c1 := band_true hc
        have c2 := band_true c1.2
        right
        exact ⟨by omega, (hU _).mp ((tb_iff _ _).mp c1.1), nbrB_true c2.1, nzB_true hder c2.2⟩

theorem treeGo_sound {t L m P F n nd : Nat} {S : Nat → Prop}
    (hder : ∀ k, k < m → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (hF : ∀ v, F.testBit v = true → Forced t S v) :
    ∀ (fuel k Uk r : Nat) (Ul : List Nat), treeGo t L m P F n nd fuel k Uk r = true →
      (∀ v, Uk.testBit v = true ↔ v ∈ Ul) → Forest t S Ul r →
      ∃ (U : List Nat) (r' : Nat), Forest t S U r' ∧ (∀ v, v < n → Forced t S v ∨ v ∈ U) ∧
        nd + 6 + 2 * r' ≤ 4 * n := by
  intro fuel
  induction fuel with
  | zero =>
    intro k Uk r Ul h hU hfor
    have h1 := band_true (show band (allLt n (fun v => bor (tb F v) (tb Uk v)))
      (Nat.ble (Nat.add (Nat.add nd 6) (Nat.mul 2 r)) (Nat.mul 4 n)) = true from h)
    refine ⟨Ul, r, hfor, ?_, Nat.le_of_ble_eq_true h1.2⟩
    intro v hv
    have h2 : bor (tb F v) (tb Uk v) = true := allLt_true h1.1 v hv
    rcases bor_true h2 with h3 | h3
    · exact Or.inl (hF v ((tb_iff _ _).mp h3))
    · exact Or.inr ((hU v).mp ((tb_iff _ _).mp h3))
  | succ fuel ih =>
    intro k Uk r Ul h hU hfor
    have h0 : Nat.rec (motive := fun _ => Bool) false
        (fun x _ => treeGo t L m P F n nd fuel (Nat.add k 1)
          (Nat.lor Uk (Nat.shiftLeft 1 (fld (fld P (Nat.add 154 (Nat.mul 21 k)) 21) 0 4))) (Nat.add r x))
        (treeB t L m F Uk (fld P (Nat.add 154 (Nat.mul 21 k)) 21)) = true := h
    generalize fld P (Nat.add 154 (Nat.mul 21 k)) 21 = E at h0
    cases hx : treeB t L m F Uk E with
    | zero =>
      rw [hx] at h0
      exact ff h0
    | succ x =>
      rw [hx] at h0
      have h1 : treeGo t L m P F n nd fuel (Nat.add k 1) (Uk ||| (1 <<< (fld E 0 4))) (Nat.add r x) = true := h0
      obtain ⟨ha, na, hnot, hcase⟩ := treeB_sound hder hF hU hx
      have hU' : ∀ v, (Uk ||| (1 <<< (fld E 0 4))).testBit v = true ↔ v ∈ (fld E 0 4) :: Ul := by
        intro v
        rw [or_shl_testBit, hU v, List.mem_cons]
        constructor
        · intro h
          rcases h with h | h
          · exact Or.inr h
          · exact Or.inl h.symm
        · intro h
          rcases h with h | h
          · exact Or.inr h.symm
          · exact Or.inl h
      rcases hcase with e | ⟨e, hp, np, hz⟩
      · rw [e] at h1
        exact ih _ _ _ _ h1 hU' (Forest.root hfor ha na hnot)
      · rw [e] at h1
        exact ih _ _ _ _ h1 hU' (Forest.child hfor ha na hnot hp np hz)

theorem boundB_true {t L m nd V P : Nat} {S : Nat → Prop}
    (hder : ∀ k, k < m → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (hV : ∀ v, V.testBit (288 + v) = true → Forced t S v) (h : boundB t L m nd V P = true) :
    Bound t S nd := by
  have h0 : forceGo t L m P (fun F => treeGo t L m P F (nv t) nd (fld P 150 4) 0 0 0) (fld P 0 3) 0
      (V >>> 288) = true := h
  have hF0 : ∀ v, (V >>> 288).testBit v = true → Forced t S v := by
    intro v hb
    rw [Nat.testBit_shiftRight] at hb
    exact hV v hb
  obtain ⟨F', hF', hc⟩ := forceGo_sound hder _ _ _ h0 hF0
  have hc' : treeGo t L m P F' (nv t) nd (fld P 150 4) 0 0 0 = true := hc
  exact treeGo_sound hder hF' _ _ _ _ [] hc' zero_bits Forest.nil

/-- The test of a record is sound for a set of darts whose bits are those of the union below `288`, if the bits
of the union from `288` on belong to forced vertices. -/
theorem leafB_true {t L m PT nd V rec : Nat} {S : Nat → Prop}
    (hder : ∀ k, k < m → Der true t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)))
    (hS : ∀ i, S i ↔ (i < 288 ∧ V.testBit i = true)) (hV : ∀ v, V.testBit (288 + v) = true → Forced t S v)
    (h : leafB t L m PT nd V rec = true) : Single S ∨ Pair t S ∨ Bound t S nd := by
  rcases bor_true h with h1 | h1
  · exact Or.inl (singleB_true hS (band_true h1).2)
  · rcases bor_true h1 with h2 | h2
    · exact Or.inr (Or.inl (pairB_true hS hder (band_true h2).2))
    · exact Or.inr (Or.inr (boundB_true hder hV (band_true h2).2))

/-! ## The test of a hint -/

/-- Darts in a closed support are the union of precisely the classes it meets.
The low 288 bits give its darts and the upper bits mark forced vertices.
The same union indexes every further test on this support. -/
theorem coverGo_closed_sets {t nd : Nat} {comps : List Nat} (hcl : Classes t comps nd)
    (cover : coverGo t comps 0 = true) :
    (∃ l : List Nat, l.Nodup ∧ (∀ i, Dart t i ↔ i ∈ l) ∧ l.length = nd) ∧
    ∀ S : Nat → Prop, SClosed t S → (∃ i, S i) →
      ∃ T : List Nat, T.Sublist comps ∧
        let V := T.foldl (fun a c => a ||| c) 0
        V % 2^288 ≠ 0 ∧ (∀ i, S i ↔ i < 288 ∧ V.testBit i = true) ∧
          ∀ v, V.testBit (288+v) = true → Forced t S v := by
  obtain ⟨hclass, l, l1, l2, l3, l4⟩ := coverGo_sound hcl cover List.nodup_nil zero_bits
  refine ⟨⟨l,l1,l2,by simpa only [List.length_nil, Nat.zero_add] using l3⟩, ?_⟩
  intro S hS hne
  obtain ⟨T, hT, hmet⟩ := exists_met S comps
  -- a class that the set meets lies in the set
  have hin : ∀ C ∈ T, ∀ i, i < 288 → C.testBit i = true → S i := by
    intro C hC i hi hb
    have hCc := hT.subset hC
    obtain ⟨i0, hi0, hb0, hS0⟩ := (hmet C hCc).mp hC
    obtain ⟨k, r, lC, hr, c1, c2, c3, c4, c5⟩ := hclass C hCc
    have j0 := closed_joined hS hr (c3 i0 ((c2 i0 hi0).mp hb0)).2
    have ji := closed_joined hS hr (c3 i ((c2 i hi).mp hb)).2
    exact ji.2.mpr (j0.2.mp hS0)
  -- the bits of the union of these classes
  have hVS : ∀ i, S i ↔ (i < 288 ∧ (T.foldl (fun a c => a ||| c) 0).testBit i = true) := by
    intro i
    constructor
    · intro hi
      have hdi := hS.1 i hi
      have hi288 := (dart_iff.mp hdi).1
      rcases l4 i hdi with hm | ⟨C, hC, hb⟩
      · cases hm
      · have hCT : C ∈ T := (hmet C hC).mpr ⟨i, hi288, hb, hi⟩
        exact ⟨hi288, (foldl_or_testBit T 0 i).mpr (Or.inr ⟨C, hCT, hb⟩)⟩
    · intro hi
      rcases (foldl_or_testBit T 0 i).mp hi.2 with h0 | ⟨C, hC, hbC⟩
      · rw [Nat.zero_testBit] at h0
        exact ff h0
      · exact hin C hC i hi.1 hbC
  have hVF : ∀ v, (T.foldl (fun a c => a ||| c) 0).testBit (288 + v) = true → Forced t S v := by
    intro v hb
    rcases (foldl_or_testBit T 0 (288 + v)).mp hb with h0 | ⟨C, hC, hbC⟩
    · rw [Nat.zero_testBit] at h0
      exact ff h0
    · obtain ⟨k, r, lC, hr, c1, c2, c3, c4, c5⟩ := hclass C (hT.subset hC)
      obtain ⟨i, hi, e⟩ := c4 v hbC
      have hi288 := (dart_iff.mp (c3 i hi).1).1
      have hSi := hin C hC i hi288 ((c2 i hi288).mpr hi)
      rw [← e]; exact Forced.supp hSi
  obtain ⟨i, hi⟩ := hne
  have hbit := (hVS i).mp hi
  have hlow : ((T.foldl (fun a c => a ||| c) 0) % 2^288).testBit i = true := by
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    exact hbit
  exact ⟨T,hT,ne_zero_of_testBit hlow,hVS,hVF⟩

theorem supportGo_true {t : Nat} {fs : List (List Nat)} {L m H PT : Nat} {comps : List Nat} {nd : Nat}
    (hcl : Classes t comps nd) (h : supportGo t fs L m H PT comps nd = true) : Support t := by
  have h1 := band_true h
  have h2 := band_true h1.2
  have h3 := band_true h2.2
  have h4 := band_true h3.2
  have hf : ∀ f ∈ fs, WalkFrom t (lastN f) f := fun f hm =>
    walkB_true (show walkB t f (lastN f) = true from allL_true h3.1 f hm)
  have hder := entries_sound hf h4.1
  obtain ⟨⟨l, hn, hd, hlen⟩, closed⟩ := coverGo_closed_sets hcl h1.1
  refine ⟨l, hn, hd, hlen ▸ Nat.le_of_ble_eq_true h2.1, ?_⟩
  intro S hS hne
  obtain ⟨T, hT, hne, hVS, hVF⟩ := closed S hS hne
  rcases unionsGo_sound h4.2 T hT with empty | ⟨I, hI⟩
  · exact (hne empty).elim
  · rw [hlen]
    exact leafB_true hder hVS hVF hI

/-- The test of the stress supports is sound. -/
theorem supportB_true {t hint : Nat} (h : supportB t hint = true) : Support t := by
  have h' : supportAt t hint (fld hint 0 4) (fld hint 4 9) (fld hint 13 6) (fld hint 19 7) = true := h
  unfold supportAt at h'
  exact supportGo_true (compsGo_classes _ _ _ _ _ _ _) h'

/-- If the kernel accepts the test of the stress supports for a list of maps of a table, every map of the list
has the property. -/
theorem supportChunk_sound {tab is hs : List Nat} (h : supportChunk tab is hs = true) :
    ∀ i ∈ is, Support (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨x, hx⟩ := all2_true (p := fun i h => supportB (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact supportB_true hx

end LinePackings.Certificates.Map
