module

public import LinePackings.Certificates.Map.GramVecStatement
public import LinePackings.Certificates.Map.OrientReal

/-!
# Trees whose leaves may end without room for a further line: the statement

A map of the list for `N` lines may have fewer than `N` vertices: the lines without a contact are no vertices.
Such a line has an inner product of an absolute value below the coherence with every vertex.

* `HasRoom n c x`: a unit vector `y` of `ℝ³` with `|⟨y, x_i⟩| < c` for all `i < n`.
* `GramNoRoom P t`: no configuration of unit vectors whose determinants have the signs that the map `t`
  prescribes and whose inner products satisfy its system with the range `P` of the coherence leaves room for a
  further line.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- A further line has room beside the vectors `x_i`, `i < n`, at the coherence `c`. -/
def HasRoom (n : Nat) (c : ℝ) (x : Nat → Fin 3 → ℝ) : Prop :=
  ∃ y : Fin 3 → ℝ, dot3 y y = 1 ∧ ∀ i, i < n → |dot3 y (x i)| < c

/-- No configuration with the map `t` and a coherence in the range `P` leaves room for a further line. -/
def GramNoRoom (P : GPar) (t : Nat) : Prop :=
  ∀ (c : ℝ) (x : Nat → Fin 3 → ℝ), (∀ i, i < nv t → dot3 (x i) (x i) = 1) → Realizes true t x →
    GramSat P t c (fun i j => dot3 (x i) (x j)) → ¬ HasRoom (nv t) c x

end LinePackings.Certificates.Map
