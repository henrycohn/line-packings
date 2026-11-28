module

public import LinePackings.Certificates.Map.AngleKernel
public import Init.Data.List.FinRange

/-! # Checking angle incidences directly on the packed dart bits

All vertex labels are twice the projective index plus the sheet. A diagonal
Gram entry is unchanged by exchanging its ends or by changing both sheets.
-/

@[expose] public section
namespace LinePackings.Certificates.AngleChecks
open LinePackings.Certificates.Map

def opposite (a b : Nat) : Prop :=
  a/2 = b/2 ∧ decide (a%2 = 1) = !(decide (b%2 = 1))

instance (a b : Nat) : Decidable (opposite a b) := by unfold opposite; infer_instance

def sameDiagonal (a b u v : Nat) : Prop :=
  (a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨
    (opposite a u ∧ opposite b v) ∨ (opposite a v ∧ opposite b u)

instance (a b u v : Nat) : Decidable (sameDiagonal a b u v) := by unfold sameDiagonal; infer_instance

noncomputable def contact (t a b : Nat) : Bool :=
  dartB t (24*(a/2) + 2*(b/2) + ((decide (a%2 = 1)).xor (decide (b%2 = 1))).toNat)

noncomputable def tail (N d : Nat) : Nat := (2*(d%288/24) + d/288) % (2*N)

noncomputable def center (N d : Nat) : Nat := (2*(d/24)) % (2*N)
noncomputable def left (N d : Nat) : Nat := (d%24) % (2*N)
noncomputable def right (N t d : Nat) : Nat := (nxt t d % 24) % (2*N)

noncomputable def cornerB (N t d : Nat) : Bool :=
  contact t (center N d) (left N d) && contact t (center N d) (right N t d)

noncomputable def quad (N t : Nat) (f cs : List Nat) : Bool :=
  let v (i : Fin 4) := tail N (f.getD i.val 0)
  decide (∀ i j : Fin 4, v i = v j → i = j) &&
    (List.finRange 4).all fun i =>
      let d := cs.getD i.val 0
      cornerB N t d && contact t (v i) (v (i+1)) &&
        !contact t (v i) (v (i+2)) && decide (sameDiagonal (left N d) (right N t d) (v (i-1)) (v (i+1)))

noncomputable def face (N t : Nat) (f : List Nat) : Bool :=
  let cs := cornersB f (lastN f)
  (cs.all fun d => dartB t d && cornerB N t d && left N d != right N t d &&
      (contact t (left N d) (right N t d) == (f.length == 3))) &&
    (f.length != 4 || quad N t f cs)

/-- Check the local rows with every allowed choice of first dart. -/
noncomputable def starts (N t : Nat) (fs : List (List Nat)) : Bool :=
  fs.all fun f => (List.range f.length).all fun i => face N t (f.drop i ++ f.take i)

end LinePackings.Certificates.AngleChecks
