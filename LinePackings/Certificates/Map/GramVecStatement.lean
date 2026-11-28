module

public import LinePackings.Certificates.Map.Coordinates
public import LinePackings.Certificates.Map.GramStatement
public import LinePackings.Certificates.Map.GramVecKernel
public import LinePackings.Certificates.Map.OrientReal

/-!
# Trees for inner products of vectors of `ℝ³`: the statements

The system `GramSat P t c g` of a map (`LinePackings.Certificates.Map.GramStatement`) has the unknowns `c` and `g i j`. In a
configuration of lines the numbers `g i j` are the inner products of unit vectors of `ℝ³`, one for every vertex.
`GramVecInfeasible P t` states that no unit vectors `x i` of `ℝ³` exist whose inner products satisfy the system.
It follows from `GramInfeasible P t` by `gramVec_of_gram`. The vector-specific
rules in `LinePackings.Certificates.Map.GramVecKernel` compute coordinates in
the frame of three vertices. Their soundness is proved in
`LinePackings.Certificates.Map.GramVecSound`.

A further part of the trees uses the signs of determinants of triples of the vectors. `GramOrientInfeasible P t`
states that no unit vectors exist whose inner products satisfy the system and whose determinants have the signs
that the map prescribes, with the neighbour circles (`Realizes true t x` of `LinePackings.Certificates.Map.OrientReal`). It
follows from `GramVecInfeasible P t`.

-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The statement of a tree for inner products with coordinates: there are no unit vectors of `ℝ³`, one for
every vertex of the map `t`, whose inner products satisfy the system of `t` with the range `P` of the
coherence. -/
def GramVecInfeasible (P : GPar) (t : Nat) : Prop :=
  ¬ ∃ (c : ℝ) (x : Nat → Fin 3 → ℝ), (∀ i, i < nv t → dot3 (x i) (x i) = 1) ∧
    GramSat P t c (fun i j => dot3 (x i) (x j))

/-- The statement of a tree for inner products with orientations: there are no unit vectors of `ℝ³`, one for
every vertex of the map `t`, whose determinants have the signs that the map prescribes and whose inner products
satisfy the system of `t` with the range `P` of the coherence. -/
def GramOrientInfeasible (P : GPar) (t : Nat) : Prop :=
  ¬ ∃ (c : ℝ) (x : Nat → Fin 3 → ℝ), (∀ i, i < nv t → dot3 (x i) (x i) = 1) ∧ Realizes true t x ∧
    GramSat P t c (fun i j => dot3 (x i) (x j))

/-- A system without solutions has no solutions by inner products of vectors. -/
theorem gramVec_of_gram {P : GPar} {t : Nat} (h : GramInfeasible P t) : GramVecInfeasible P t :=
  fun ⟨c, _, _, hS⟩ => h ⟨c, _, hS⟩

/-- A system without solutions by inner products of vectors has none with prescribed orientations. -/
theorem gramOrient_of_gramVec {P : GPar} {t : Nat} (h : GramVecInfeasible P t) : GramOrientInfeasible P t :=
  fun ⟨c, x, hx, _, hS⟩ => h ⟨c, x, hx, hS⟩

end LinePackings.Certificates.Map
