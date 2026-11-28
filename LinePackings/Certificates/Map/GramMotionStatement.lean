module

public import LinePackings.Certificates.Map.GramVecStatement
public import LinePackings.Certificates.Map.OrientReal

/-!
# Trees whose leaves may end with an improving motion: the statement

A configuration of lines with the coherence `c` whose contacts are the edges of a map is no local minimum of
the coherence if vectors `u_i` exist, one for every vertex, with

  `(s x_j - c x_i) · u_i + (s x_i - c x_j) · u_j < 0`

for every edge `(i, j)` with sign `s`. The left side is the derivative of
`s ⟨x_i, x_j⟩` when each perturbed vector `x_i + t u_i` is normalized.

* `Improves t c x u`: the vectors `u` satisfy these inequalities for all darts of the map `t`.
* `HasMotion t c x`: such vectors exist.
* `GramMotion P t`: every configuration of unit vectors whose determinants have the signs that the map `t`
  prescribes and whose inner products satisfy its system with the range `P` of the coherence has such a motion.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The vectors `u` decrease every contact of the map at the first order. -/
def Improves (t : Nat) (c : ℝ) (x u : Nat → Fin 3 → ℝ) : Prop :=
  ∀ a, Dart t a →
    dot3 (fun k => sgnR a * x (hd a) k - c * x (a / 24) k) (u (a / 24))
      + dot3 (fun k => sgnR a * x (a / 24) k - c * x (hd a) k) (u (hd a)) < 0

/-- The configuration has a motion that decreases every contact at the first order. -/
def HasMotion (t : Nat) (c : ℝ) (x : Nat → Fin 3 → ℝ) : Prop := ∃ u : Nat → Fin 3 → ℝ, Improves t c x u

/-- Every configuration with the map `t` and a coherence in the range `P` has an improving motion. -/
def GramMotion (P : GPar) (t : Nat) : Prop :=
  ∀ (c : ℝ) (x : Nat → Fin 3 → ℝ), (∀ i, i < nv t → dot3 (x i) (x i) = 1) → Realizes true t x →
    GramSat P t c (fun i j => dot3 (x i) (x j)) → HasMotion t c x

end LinePackings.Certificates.Map
