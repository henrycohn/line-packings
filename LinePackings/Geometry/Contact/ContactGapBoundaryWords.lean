module

public import LinePackings.Census.GapWordIntervals
public import LinePackings.Geometry.Contact.ContactMarkedOrder

/-! # The original darts of a cut give exactly the source gap vertex word

The old interval includes its return endpoint. The remaining vertices are
the reverse of the INTERNAL original face path, with the closing root
retained on both original lists. No vertex is renamed in this identity.
-/

public section

namespace LinePackings

theorem take_one_ofFn {α : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → α) :
    (List.ofFn v).take 1 = [v ⟨0,hn⟩] := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.ofFn_succ,List.take_succ_cons,List.take_zero]
    simp only [Fin.mk_zero]

theorem closed_ofFn_getElem {α : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → α)
    (i : ℕ) (hi : i ≤ n) :
    (List.ofFn v ++ [v ⟨0,hn⟩])[i]'(by rw [List.length_append,List.length_ofFn,List.length_singleton]; omega) =
      v ⟨i%n,Nat.mod_lt _ hn⟩ := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hlt),List.getElem_ofFn]
    apply congrArg v
    apply Fin.ext
    exact (Nat.mod_eq_of_lt hlt).symm
  · subst i
    have hindex : (⟨n%n,Nat.mod_lt n hn⟩ : Fin n) = ⟨0,hn⟩ := Fin.ext (Nat.mod_self n)
    rw [hindex]
    exact List.getElem_concat_length (by rw [List.length_ofFn]) _

theorem contact_gap_vertex_word {V : Type*} (G : SimpleGraph V) {n L R S J K : ℕ}
    (hn : 0 < n) (hL : 0 < L) (hRS : R < S) (hSL : S ≤ L) (hJK : J < K) (hKn : K ≤ n)
    (d : Fin n → G.Dart) (f : Fin L → G.Dart)
    (hhead : ∀ i, (f i).snd = (f (finRotate L i)).fst)
    (gap : Fin ((K-J)+(S-R)) → G.Dart)
    (hold : ∀ i, ∀ hi : i.val < K-J, gap i = d ⟨J+i.val,by omega⟩)
    (hclose : ∀ i : Fin (S-R), gap ⟨K-J+i.val,by omega⟩ = (f ⟨R+i.rev.val,by have := i.rev.isLt; omega⟩).symm)
    (hend : (f ⟨S%L,Nat.mod_lt S hL⟩).fst = (d ⟨K%n,Nat.mod_lt K hn⟩).fst) :
    List.ofFn (fun i => (gap i).fst) = Census.gapBoundaryWord
      (List.ofFn (fun i => (d i).fst))
      (List.ofFn (fun i => (f i).fst) ++ [(f ⟨0,hL⟩).fst]) (R,J) (S,K) := by
  have hl : 0 < S-R := by omega
  have hBlen : (List.ofFn (fun i => (d i).fst)).length = n := List.length_ofFn
  have hPlen : (List.ofFn (fun i => (f i).fst) ++ [(f ⟨0,hL⟩).fst]).length = L+1 := by
    rw [List.length_append,List.length_ofFn,List.length_singleton]
  apply Census.ofFn_gapBoundaryWord _ _ (R,J) (S,K) hJK (by rw [hBlen]; exact hKn) hRS (by rw [hPlen]; omega)
  · intro i hi
    simp only [take_one_ofFn hn]
    rw [closed_ofFn_getElem hn _ (J+i.val) (by omega)]
    by_cases hilt : i.val < K-J
    · rw [hold i hilt]
      apply congrArg (fun j => (d j).fst)
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (by omega : J+i.val < n)).symm
    · have hieq : i.val = K-J := by omega
      let z : Fin (S-R) := ⟨0,hl⟩
      have hz : z.rev.val = S-R-1 := by rw [Fin.val_rev]
      have hidx : i = (⟨K-J+z.val,by omega⟩ : Fin ((K-J)+(S-R))) := Fin.ext (by change i.val = K-J+0; omega)
      rw [hidx,hclose]
      change (f ⟨R+z.rev.val,by have := z.rev.isLt; omega⟩).snd = _
      rw [hhead]
      have hnext : finRotate L (⟨R+z.rev.val,by have := z.rev.isLt; omega⟩ : Fin L) =
          ⟨S%L,Nat.mod_lt S hL⟩ := by
        apply Fin.ext
        have h := finRotate_pow_val (⟨R+z.rev.val,by have := z.rev.isLt; omega⟩ : Fin L) 1
        rw [pow_one] at h
        rw [h]
        change (R+z.rev.val+1)%L = S%L
        rw [hz]
        congr 1
        omega
      rw [hnext,hend]
      apply congrArg (fun j => (d j).fst)
      apply Fin.ext
      change K%n = (J+(K-J+0))%n
      congr 1
      omega
  · intro i hi
    let c := i.val-(K-J)
    have hc0 : 0 < c := by dsimp only [c]; omega
    have hcl : c < S-R := by dsimp only [c]; have := i.isLt; omega
    let z : Fin (S-R) := ⟨c,hcl⟩
    have hz : z.rev.val = S-R-1-c := by rw [Fin.val_rev]; change S-R-(c+1) = S-R-1-c; omega
    have hidx : i = (⟨K-J+z.val,by omega⟩ : Fin ((K-J)+(S-R))) := Fin.ext (by change i.val = K-J+c; dsimp only [c]; omega)
    have hbound : S-c < L := by omega
    have hnext : finRotate L (⟨R+z.rev.val,by have := z.rev.isLt; omega⟩ : Fin L) = ⟨S-c,hbound⟩ := by
      apply Fin.ext
      have h := finRotate_pow_val (⟨R+z.rev.val,by have := z.rev.isLt; omega⟩ : Fin L) 1
      rw [pow_one] at h
      rw [h]
      have hsum : R+z.rev.val+1 = S-c := by rw [hz]; omega
      rw [hsum,Nat.mod_eq_of_lt hbound]
    have hvalue : (gap i).fst = (f ⟨S-c,hbound⟩).fst := by
      rw [hidx,hclose]
      change (f ⟨R+z.rev.val,by have := z.rev.isLt; omega⟩).snd = _
      rw [hhead,hnext]
    rw [hvalue,List.getElem_append_left (by rw [List.length_ofFn]; exact hbound),List.getElem_ofFn]

end LinePackings
