# Proof structure

An unoriented line is represented by a unit vector, with either sign
allowed. A packing requires the represented lines to be distinct.
Coherence is the maximum absolute inner product between distinct
representatives. Congruence allows a linear isometry, a permutation of
the representatives, and independent sign changes. [Definitions](LinePackings/Basic.lean)

The theorem for each size gives the minimum coherence, realizes it by
explicit coordinates, and characterizes every packing that attains it.
For nine lines in three dimensions there are two distinct congruence
classes. The ten-line theorem describes a closed two-parameter family and
identifies exactly when two parameter choices are congruent. Eleven lines
give the pole and two staggered pentagons. The twelve-line construction
consists of the lines through opposite vertices of a rhombicuboctahedron.
[Three-dimensional results](LinePackings/DimensionThree.lean) · [Four-dimensional results](LinePackings/DimensionFour.lean)

## Geometric and finite arguments

The small cases use direct geometric arguments, Gram matrices, and frame
bounds. For the larger three-dimensional cases, the proof studies signed
contact maps of competitive packings. A checked census supplies the maps
that can occur. Exact angle, Gram, and stress certificates exclude the
remaining alternatives, and geometric arguments identify the realizations
that give the equality cases.

The census, certificate inputs, and arithmetic checks are part of the
Lean source. The soundness theorems connect each finite check to a
geometric conclusion.

## Source modules

- `DimensionThree` and `DimensionFour` contain the statements and proofs by dimension and size.
- `Geometry` contains the shared contact geometry, disk constructions, frame bounds, and Gram matrix theory.
- `Arithmetic` contains exact interval and polynomial calculations. `Optimality` contains shared stress and motion arguments.
- `Census` verifies the finite search and its connection to contact maps.
- `Certificates` contains the finite rule checkers and the data for their applications.
