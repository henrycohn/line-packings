module

public import LinePackings.Census.InitialEdgeEncoding
public import LinePackings.Geometry.OrderedTraversalPrefixes
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Basic

/-! # A simple projective face has no repeated cyclic endpoint pair -/

public section

namespace LinePackings.Census

private theorem finRotate_val_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  let : NeZero n := i.neZero
  rw [finRotate_apply]
  simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod]

theorem cyclic_edge_keys_injective {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℕ)
    (hv : Function.Injective v) :
    Function.Injective (fun i => orderedPair (v i) (v (finRotate n i))) := by
  intro i j h
  have hIndices := (orderedPair_eq_iff_of_injective v hv i (finRotate n i) j (finRotate n j)).mp h
  have hRaw : orderedPair i.val (finRotate n i).val = orderedPair j.val (finRotate n j).val := by
    rcases hIndices with ⟨hij,_⟩ | ⟨hij,hji⟩
    · rw [hij]
    · exact (orderedPair_eq_iff _ _ _ _).mpr
        (Or.inr ⟨congrArg Fin.val hij,congrArg Fin.val hji⟩)
  rw [finRotate_val_mod,finRotate_val_mod] at hRaw
  exact Fin.ext (cyclic_orderedPair_injective n hn i.val j.val i.isLt j.isLt hRaw)

theorem cyclic_edge_keys_nodup {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℕ)
    (hv : Function.Injective v) :
    (List.ofFn (fun i => orderedPair (v i) (v (finRotate n i)))).Nodup :=
  List.nodup_ofFn.mpr (cyclic_edge_keys_injective hn v hv)

theorem projected_key_not_mem_prefix {α β : Type*} [DecidableEq β] {n : ℕ}
    (values : Fin n → α) (key : α → β) (hkey : Function.Injective (fun i => key (values i)))
    (i : Fin n) : key (values i) ∉ ((List.ofFn values).take i.val).map key := by
  have hNodup : ((List.ofFn values).map key).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr hkey
  have h := projected_entry_not_mem_prefix key (List.ofFn values) hNodup i.val
    (by rw [List.length_ofFn]; exact i.isLt)
  simpa only [List.getElem_ofFn] using h

end LinePackings.Census
