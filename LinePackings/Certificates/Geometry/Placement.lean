module

public import LinePackings.Certificates.Geometry.Coordinates
public import LinePackings.Certificates.Map.GramRoomStatement
public import LinePackings.Certificates.Map.GramPlaceStatement
public import LinePackings.Geometry.Contact.ContactStars

/-! # Isolated representatives occupy the missing places of the contact map -/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

/-- In catalogue labels the active vertices precede all isolated lines. Each
of the latter has strict slack against the core. The complete suffix supplies
one simultaneous placement, including its mutual Gram inequalities. -/
theorem placed_of_contact_core {N n : ℕ} {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1)
    (hn : n ≤ N) (hactive : ∀ i : Fin N, (contactNeighbors X i).Nonempty → i.val < n) :
    Placed n (N - n) (coherence X) (mapCoordinates X) := by
  refine ⟨fun a ha => mapCoordinates_unit hunit (n + a) (by omega), ?_, ?_⟩
  · intro a ha j hj
    let i : Fin N := ⟨n + a, by omega⟩
    let k : Fin N := ⟨j, hj.trans_le hn⟩
    have hik : i ≠ k := by
      intro heq
      have he : n + a = j := congrArg Fin.val heq
      omega
    rw [dot3_mapCoordinates X i k]
    refine lt_of_le_of_ne (abs_inner_le_coherence X hik) ?_
    intro contact
    have hi := hactive i ⟨k, mem_contactNeighbors.mpr ⟨hik.symm, contact⟩⟩
    exact (Nat.not_lt_of_le (Nat.le_add_right n a)) hi
  · intro a b hab hb
    let i : Fin N := ⟨n + a, by omega⟩
    let j : Fin N := ⟨n + b, by omega⟩
    rw [dot3_mapCoordinates X i j]
    apply abs_inner_le_coherence X
    intro heq
    have he : n + a = n + b := congrArg Fin.val heq
    omega

theorem hasRoom_of_placed {n k : ℕ} {c : ℝ} {x : ℕ → Fin 3 → ℝ}
    (hk : 0 < k) (hp : Placed n k c x) : HasRoom n c x := by
  refine ⟨x n, ?_, ?_⟩
  · simpa only [Nat.add_zero] using hp.1 0 hk
  · simpa only [Nat.add_zero] using hp.2.1 0 hk

end LinePackings.Certificates
