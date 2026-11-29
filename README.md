# LinePackings

This repository is associated with the following paper, which should be
cited instead of the repository:

Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and
Mitchell A. Taylor, *Small real projective codes*, Hexagon preprint, 2026,
hexagon:[2611.01288](https://hexagonmath.org/2611.01288).

This Lean library proves optimality and classifies the equality cases for
one through twelve unoriented lines in real three-dimensional space, and
for eleven and twelve lines in real four-dimensional space. All finite
certificate data are Lean declarations in this package.

## Build

From this directory, with Elan installed, run the following commands. The
Lake file pins the matching Mathlib v4.36.0 release.

```sh
elan toolchain install leanprover/lean4:v4.36.0
printf '%s\n' 'leanprover/lean4:v4.36.0' > lean-toolchain
lake update
lake build +LinePackings:olean
```

`lake update` fetches Mathlib's precompiled cache. The build checks every
result through the root `LinePackings` import. To check just the twelve-line
result in three dimensions, use
`lake build +LinePackings.DimensionThree.Twelve:olean`.

## Statements

`import LinePackings` exposes all fourteen theorems. The three-dimensional
results are `LinePackings.main3_one` through `LinePackings.main3_twelve`.
The four-dimensional results are `LinePackings.main4_eleven` and
`LinePackings.main4_twelve`.

```lean
import LinePackings.DimensionThree.Twelve

#check LinePackings.main3_twelve
#print axioms LinePackings.main3_twelve
```

The proof guide describes the mathematical definitions, the dependence on
finite checks, and where to find the main arguments. [Proof guide](PROOF.md)
