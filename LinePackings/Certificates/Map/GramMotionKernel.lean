module

public import LinePackings.Certificates.Map.GramRoomKernel

/-!
# Trees whose leaves may end with an improving motion: the test

A plain node of the second kind: its entries are accepted claims, and the state after them passes the test
`motionB`. The data hold an integer `a_ik` for all vertices `i`, `k`, in fields of 16 bits: 15 bits for the
absolute value and one bit that is `1` for a positive number. They stand for the vectors

  `u_i = ∑_k a_ik x_k`,

and for a dart from `i` to `j` with the sign `s` the number of the statement is

  `∑_k a_ik (s g_jk - c g_ik) + ∑_k a_jk (s g_ik - c g_jk)`,

with the inner products `g`. The test bounds every term from above on the ranges of the state and on the range
of `c`: for a positive coefficient by the upper end of `s g` and a lower bound of `c g`, for a negative one by
the lower end and an upper bound; a bound of `c g` is the product of an end of the range of `g` and of the end
of the range of `c` that the sign of this end selects. The bounds are differences of natural numbers, and the
test adds their two parts for all terms of a dart and compares the two sums.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The absolute value of the coefficient `(i, k)` of the data `X`. -/
noncomputable def mMag (X i k : Nat) : Nat :=
  Nat.land (Nat.shiftRight X (Nat.mul 16 (Nat.add (Nat.mul 16 i) k))) 32767

/-- The coefficient `(i, k)` is positive. -/
noncomputable def mPos (X i k : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight X (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 i) k)) 15)) 1) 1

/-- The end of the range `[clo, chi]` of `c` for a lower bound of `c g`, with `g` in the range `R`. -/
noncomputable def cLow (clo chi R : Nat) : Nat := Bool.rec (motive := fun _ => Nat) chi clo (Nat.ble B1 (rLo R))

/-- The end of the range of `c` for an upper bound of `c g`. -/
noncomputable def cUp (clo chi R : Nat) : Nat := Bool.rec (motive := fun _ => Nat) clo chi (Nat.ble B1 (rHi R))

/-- The positive part of an upper bound of `± m (s g_A - c g_B)`, times `2^96`, for `g_A`, `g_B` in the ranges
`RA`, `RB`; the sign of the coefficient is positive if `pos`, and `s` is the sign of the dart. -/
noncomputable def mtP (pos : Bool) (m : Nat) (s : Bool) (RA RB clo chi : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Nat.mul m (Nat.add (Nat.mul B1 DN) (Nat.mul (cUp clo chi RB) (rHi RB))))
    (Nat.mul m (Nat.add (Nat.mul (shi s RA) DN) (Nat.mul (cLow clo chi RB) B1)))
    pos

/-- The negative part of this bound. -/
noncomputable def mtN (pos : Bool) (m : Nat) (s : Bool) (RA RB clo chi : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Nat.mul m (Nat.add (Nat.mul (slo s RA) DN) (Nat.mul (cUp clo chi RB) B1)))
    (Nat.mul m (Nat.add (Nat.mul B1 DN) (Nat.mul (cLow clo chi RB) (rLo RB))))
    pos

/-- The dart from `i` to `j` with the sign `s`: the sums of the two parts of the bounds of the terms of the
vertices below `k`, added to `P` and `N`, satisfy `P < N`. -/
noncomputable def motGo (clo chi St X i j : Nat) (s : Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun P N => Nat.ble (Nat.add P 1) N)
    (fun k ih P N =>
      ih
        (Nat.add (Nat.add P (mtP (mPos X i k) (mMag X i k) s (slot St j k) (slot St i k) clo chi))
          (mtP (mPos X j k) (mMag X j k) s (slot St i k) (slot St j k) clo chi))
        (Nat.add (Nat.add N (mtN (mPos X i k) (mMag X i k) s (slot St j k) (slot St i k) clo chi))
          (mtN (mPos X j k) (mMag X j k) s (slot St i k) (slot St j k) clo chi)))

/-- The vectors of the data `X` decrease every contact of the map at the first order, on the ranges of the
state `St` and for every `c` in `[clo, chi]`. -/
noncomputable def motionB (t clo chi St X : Nat) : Bool :=
  allLt (Nat.mul 24 (nv t)) (fun a =>
    bor (bnot (dartB t a)) (motGo clo chi St X (Nat.div a 24) (hd a) (evenB a) (nv t) 0 0))

/-- The test of a plain node: the first bit of its body selects a derivation that ends with a contradiction or
one after which the configuration has an improving motion. -/
noncomputable def plainM (t L mo : Nat) (csl : List (List Nat)) (clo chi St m X : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (vfold true L mo t csl clo chi m (Nat.shiftRight X 1) St)
    (vfin (motionB t clo chi) L mo t csl clo chi m (Nat.shiftRight X 1) St)
    (Nat.beq (Nat.land X 1) 1)

/-- The test of the tree of a map whose leaves may end with an improving motion. -/
noncomputable def gramMB (P : GPar) (t h : Nat) : Bool := gramOG (plainM t) P t h

/-- The test of `gramMB` for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramMChunk (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramMB P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
