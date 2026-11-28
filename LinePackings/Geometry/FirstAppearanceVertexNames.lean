module

public import LinePackings.Geometry.FirstAppearancePermutations
public import LinePackings.Census.NameEncoding
public import LinePackings.Geometry.Contact.LiftedContacts

/-! # Signed source names for one complete ordered vertex traversal

The original first boundary half is prescribed. Interior occurrences of
one projective label have one lift. The theorem constructs one permutation,
one sign choice and a total raw name map; source sheet statements concern
the represented traversal. Unused projective labels complete the permutation
in their original increasing order.
-/

public section

namespace LinePackings

private theorem exists_traversal_signs {N k : ℕ} (first : Fin k → LiftedVertex N)
    (hfirst : Function.Injective (fun i => (first i).1)) (trace : List (LiftedVertex N))
    (hlift : ∀ u ∈ trace, ∀ v ∈ trace,
      u.1 ∉ Set.range (fun i => (first i).1) → u.1 = v.1 → u = v) :
    ∃ ε : Fin N → Bool,
      (∀ i, ε (first i).1 = (first i).2) ∧
      ∀ v ∈ trace, v.1 ∉ Set.range (fun i => (first i).1) → ε v.1 = v.2 := by
  classical
  have hChoice (a : Fin N) : ∃ b : Bool,
      (∀ i, (first i).1 = a → b = (first i).2) ∧
      (a ∉ Set.range (fun i => (first i).1) → ∀ v ∈ trace, v.1 = a → b = v.2) := by
    by_cases ha : a ∈ Set.range (fun i => (first i).1)
    · obtain ⟨i,hia⟩ := ha
      refine ⟨(first i).2,?_,?_⟩
      · intro j hja
        have hji := hfirst (hja.trans hia.symm)
        subst j
        rfl
      · intro hnot
        exact False.elim (hnot ⟨i,hia⟩)
    · by_cases hv : ∃ v ∈ trace, v.1 = a
      · obtain ⟨v,hv,hva⟩ := hv
        refine ⟨v.2,?_,?_⟩
        · intro i hi
          exact False.elim (ha ⟨i,hi⟩)
        · intro _ w hw hwa
          have hEq := hlift v hv w hw (by rw [hva]; exact ha) (hva.trans hwa.symm)
          exact congrArg Prod.snd hEq
      · refine ⟨false,?_,?_⟩
        · intro i hi
          exact False.elim (ha ⟨i,hi⟩)
        · intro _ v hmem hEq
          exact False.elim (hv ⟨v,hmem,hEq⟩)
  let ε (a : Fin N) := Classical.choose (hChoice a)
  refine ⟨ε,?_,?_⟩
  · intro i
    exact (Classical.choose_spec (hChoice (first i).1)).1 i rfl
  · intro v hv hnot
    exact (Classical.choose_spec (hChoice v.1)).2 hnot v hv rfl

theorem exists_first_appearance_vertex_names {N k : ℕ} (first : Fin k → LiftedVertex N)
    (hfirst : Function.Injective (fun i => (first i).1)) (trace : List (LiftedVertex N))
    (hlift : ∀ u ∈ trace, ∀ v ∈ trace,
      u.1 ∉ Set.range (fun i => (first i).1) → u.1 = v.1 → u = v) :
    ∃ ν : Equiv.Perm (Fin N), ∃ ε : Fin N → Bool, ∃ name : LiftedVertex N → ℕ,
      (∀ a, (ν a).val =
        ((List.ofFn (fun i => (first i).1)++trace.map Prod.fst++List.finRange N).eraseDups).idxOf a) ∧
      (∀ v, name v = if (ν v.1).val < k then
        if v.2.xor (ε v.1) then k+(ν v.1).val else (ν v.1).val else k+(ν v.1).val) ∧
      (∀ i, (ν (first i).1).val = i.val ∧ ε (first i).1 = (first i).2 ∧
        name (first i) = i.val ∧ name (liftedAntipode (first i)) = k+i.val) ∧
      (∀ v, Census.quotient k (name v) = (ν v.1).val ∧ name v < N+k) ∧
      (∀ v ∈ trace, Census.sheet k (name v) = v.2.xor (ε v.1)) ∧
      (∀ v ∈ trace, v.1 ∉ Set.range (fun i => (first i).1) →
        name v = k+(ν v.1).val ∧ 2*k ≤ name v ∧ Census.sheet k (name v) = false) ∧
      (∀ (before after : List (LiftedVertex N)), trace = before++after → ∀ a,
        a ∈ List.ofFn (fun i => (first i).1)++before.map Prod.fst ↔
          (ν a).val < (List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length) ∧
      (∀ (before after : List (LiftedVertex N)) v, trace = before++v::after →
        v.1 ∉ List.ofFn (fun i => (first i).1)++before.map Prod.fst →
        name v = k+(List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length) ∧
      ∀ (before after : List (LiftedVertex N)), trace = before++after → ∀ v,
        v.1 ∈ List.ofFn (fun i => (first i).1)++before.map Prod.fst →
        name v < k+(List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length := by
  classical
  obtain ⟨ν,hν,hFirst,hPrefix,hNew⟩ := exists_first_appearance_permutation_with_initial
    (fun i => (first i).1) hfirst (trace.map Prod.fst)
  obtain ⟨ε,hBitsFirst,hBitsInterior⟩ := exists_traversal_signs first hfirst trace hlift
  have hFirstRange (a : Fin N) : a ∈ Set.range (fun i => (first i).1) ↔ (ν a).val < k := by
    constructor
    · rintro ⟨i,rfl⟩
      rw [hFirst]
      exact i.isLt
    · intro h
      let i : Fin k := ⟨(ν a).val,h⟩
      refine ⟨i,ν.injective (Fin.ext ?_)⟩
      exact hFirst i
  let name (v : LiftedVertex N) := if (ν v.1).val < k then
    if v.2.xor (ε v.1) then k+(ν v.1).val else (ν v.1).val else k+(ν v.1).val
  have hCode (v : LiftedVertex N) : Census.quotient k (name v) = (ν v.1).val ∧
      Census.sheet k (name v) = if (ν v.1).val < k then v.2.xor (ε v.1) else false :=
    Census.quotient_sheet_name_code k (ν v.1).val (v.2.xor (ε v.1))
  have hInteriorName (v : LiftedVertex N) (hnot : v.1 ∉ Set.range (fun i => (first i).1)) :
      name v = k+(ν v.1).val := by
    have hge : ¬ (ν v.1).val < k := fun h => hnot ((hFirstRange _).mpr h)
    dsimp only [name]
    rw [ite_eq_right hge]
  refine ⟨ν,ε,name,hν,(fun _ => rfl),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have hFalse : (first i).2.xor (ε (first i).1) = false := by rw [hBitsFirst]; cases (first i).2 <;> rfl
    have hTrue : (!(first i).2).xor (ε (first i).1) = true := by rw [hBitsFirst]; cases (first i).2 <;> rfl
    refine ⟨hFirst i,hBitsFirst i,?_,?_⟩
    · dsimp only [name]
      rw [hFirst,ite_eq_left i.isLt,hFalse]
      simp only [Bool.false_eq_true,ite_false]
    · dsimp only [name,liftedAntipode]
      rw [hFirst,ite_eq_left i.isLt,hTrue]
      simp only [ite_true]
  · intro v
    exact ⟨(hCode v).1,Census.name_code_lt_order_cycle k (ν v.1).val N (ν v.1).isLt _⟩
  · intro v hv
    by_cases h : (ν v.1).val < k
    · exact (hCode v).2.trans (ite_eq_left h)
    · have hnot : v.1 ∉ Set.range (fun i => (first i).1) := fun hmem => h ((hFirstRange _).mp hmem)
      have hBits := hBitsInterior v hv hnot
      rw [hBits]
      simpa only [h,ite_false,Bool.xor_self] using (hCode v).2
  · intro v hv hnot
    have hge : ¬ (ν v.1).val < k := fun h => hnot ((hFirstRange _).mpr h)
    have hName := hInteriorName v hnot
    refine ⟨hName,?_,?_⟩
    · rw [hName]
      omega
    · exact (hCode v).2.trans (ite_eq_right hge)
  · intro before after hTrace a
    exact hPrefix (before.map Prod.fst) (after.map Prod.fst) (by rw [hTrace,List.map_append]) a
  · intro before after v hTrace hFresh
    have hnot : v.1 ∉ Set.range (fun i => (first i).1) := by
      rintro ⟨i,hi⟩
      exact hFresh (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,hi⟩))
    rw [hInteriorName v hnot]
    exact congrArg (k+·) (hNew (before.map Prod.fst) (after.map Prod.fst) v.1
      (by rw [hTrace,List.map_append,List.map_cons]) hFresh)
  · intro before after hTrace v hv
    have hslot := (hPrefix (before.map Prod.fst) (after.map Prod.fst)
      (by rw [hTrace,List.map_append]) v.1).mp hv
    have hBound := Census.name_code_lt_order_cycle k (ν v.1).val
      (List.ofFn (fun i => (first i).1)++before.map Prod.fst).eraseDups.length hslot (v.2.xor (ε v.1))
    change name v < _ at hBound
    omega

end LinePackings
