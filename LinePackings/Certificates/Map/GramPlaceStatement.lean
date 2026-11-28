module

public import LinePackings.Certificates.Map.GramNearStatement

/-!
# Trees whose leaves may end with a cover of the places of the missing lines: the statement

A map of the list for `N` lines may have `n < N` vertices: the lines without a contact are no vertices. Such a
line has an inner product of an absolute value below the coherence with every vertex, and the inner products
of two of them have absolute values of at most the coherence.

* `Placed n k c x`: the vectors `x_n, …, x_(n + k - 1)` are `k` further lines beside the vectors `x_i`,
  `i < n`.
* `GramPlace P N t n Xc ε`: every configuration of unit vectors whose determinants have the signs that the map
  `t` prescribes and whose inner products satisfy its system with the range `P` of the coherence, together
  with further lines up to the number `N`, lies near the candidate with the coordinates `Xc`, with some
  assignment (`NearCandN`).
* `GramNoPlace P N t`: no such configuration has further lines up to the number `N`.

The local isolation arguments identify competitive packings inside the
candidate's coordinate tolerance.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Certificates.CandidateCoordinates

/-- The vectors `x_(n + a)`, `a < k`, are further lines beside the vectors `x_i`, `i < n`, at the coherence
`c`: unit vectors whose inner products with the `x_i` have absolute values below `c`, and whose inner products
among each other have absolute values of at most `c`. -/
def Placed (n k : Nat) (c : ℝ) (x : Nat → Fin 3 → ℝ) : Prop :=
  (∀ a, a < k → dot3 (x (n + a)) (x (n + a)) = 1) ∧
    (∀ a, a < k → ∀ i, i < n → |dot3 (x (n + a)) (x i)| < c) ∧
    ∀ a b, a < b → b < k → |dot3 (x (n + a)) (x (n + b))| ≤ c

/-- Every configuration with the map `t`, a coherence in the range `P` and further lines up to the number `N`
lies near the candidate. -/
def GramPlace (P : GPar) (N t n : Nat) (Xc : Nat → Nat → ℝ) (ε : ℝ) : Prop :=
  ∀ (c : ℝ) (x : Nat → Fin 3 → ℝ), (∀ i, i < nv t → dot3 (x i) (x i) = 1) → Realizes true t x →
    GramSat P t c (fun i j => dot3 (x i) (x j)) → Placed (nv t) (N - nv t) c x →
    ∃ a, NearCandN (nv t + (N - nv t)) n Xc ε x a

/-- No configuration with the map `t` and a coherence in the range `P` has further lines up to the number
`N`. -/
def GramNoPlace (P : GPar) (N t : Nat) : Prop :=
  ∀ (c : ℝ) (x : Nat → Fin 3 → ℝ), (∀ i, i < nv t → dot3 (x i) (x i) = 1) → Realizes true t x →
    GramSat P t c (fun i j => dot3 (x i) (x j)) → ¬ Placed (nv t) (N - nv t) c x

end LinePackings.Certificates.Map
