module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fin.Basic

/-! # The size of a contact core occupying an initial label segment

The set is a parameter on its whole carrier. Its prefix characterization
is proved by the geometric producer, not assumed for a source main.
-/

public section

namespace LinePackings

theorem ncard_eq_of_fin_prefix {N k : ℕ} (hk : k ≤ N) (s : Set (Fin N))
    (hMem : ∀ i : Fin N, i ∈ s ↔ i.val < k) : s.ncard = k := by
  let f (i : Fin k) : s := ⟨⟨i.val,lt_of_lt_of_le i.isLt hk⟩,(hMem _).mpr i.isLt⟩
  have hInj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : s => x.val.val) hij)
  have hSurj : Function.Surjective f := by
    intro i
    refine ⟨⟨i.val.val,(hMem i.val).mp i.property⟩,?_⟩
    apply Subtype.ext
    exact Fin.ext rfl
  have h := Nat.card_congr (Equiv.ofBijective f ⟨hInj,hSurj⟩)
  simpa only [Nat.card_fin,Nat.card_coe_set_eq] using h.symm

end LinePackings
