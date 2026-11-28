module

/-! # Packed rotation tables

Each block contains up to 256 maps, with 1760 bits per map.
The low 1440 bits encode the rotations in five-bit fields, the next
288 bits encode the darts, and the high bits encode the number of vertices.
-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- Entry `i` of a list of numbers, and `0` beyond its end. -/
noncomputable def nthN (l : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun x _ ih i => Nat.rec (motive := fun _ => Nat) x (fun j _ => ih j) i) l i

/-- Entry `i` of the table. -/
noncomputable def entry (tab : List Nat) (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight (nthN tab (Nat.shiftRight i 8)) (Nat.mul 1760 (Nat.land i 255)))
    (Nat.sub (Nat.shiftLeft 1 1760) 1)

end LinePackings.Census.PackedDisk
