module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1808
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1809
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1810
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1811
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0451

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a72320 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1808.g72320 ⟨a72319, trivial, trivial, a72311, trivial⟩

theorem a72321 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1808.g72321 ⟨a72320, a72309, trivial⟩

theorem a72322 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1808.g72322 ⟨trivial, trivial, trivial⟩

theorem a72323 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1808.g72323 ⟨trivial, a72322, trivial⟩

theorem a72324 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1808.g72324 ⟨a72323, a72321, trivial⟩

theorem a72325 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1808.g72325 ⟨a72324, a72295, trivial⟩

theorem a72326 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1808.g72326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72327 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1808.g72327 ⟨trivial, a72326, trivial⟩

theorem a72328 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1808.g72328 ⟨trivial, a72327, trivial, trivial, trivial⟩

theorem a72329 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1808.g72329 ⟨trivial, a72328, trivial⟩

theorem a72330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1808.g72330 ⟨a72329, trivial⟩

theorem a72331 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1808.g72331 ⟨a72330, trivial, trivial⟩

theorem a72332 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1808.g72332 ⟨a72331, trivial⟩

theorem a72333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1808.g72333 ⟨a72332, trivial⟩

theorem a72334 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1808.g72334 ⟨trivial, trivial, trivial, trivial⟩

theorem a72335 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1808.g72335 ⟨trivial, a72334, trivial⟩

theorem a72336 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1808.g72336 ⟨trivial, a72335, trivial, trivial, trivial, trivial⟩

theorem a72337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1808.g72337 ⟨a72336, trivial, trivial, trivial⟩

theorem a72338 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1808.g72338 ⟨trivial, a72337, trivial⟩

theorem a72339 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1808.g72339 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72340 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1808.g72340 ⟨a72339, a72338, trivial⟩

theorem a72341 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1808.g72341 ⟨trivial, trivial, trivial, trivial⟩

theorem a72342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1808.g72342 ⟨trivial, trivial, trivial, trivial⟩

theorem a72343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1808.g72343 ⟨trivial, a72342, trivial⟩

theorem a72344 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1808.g72344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72345 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1808.g72345 ⟨a72344, a72343, a72341, trivial⟩

theorem a72346 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1808.g72346 ⟨a72345, trivial⟩

theorem a72347 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1808.g72347 ⟨trivial, trivial, trivial, trivial⟩

theorem a72348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1808.g72348 ⟨trivial, trivial, trivial, trivial⟩

theorem a72349 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1808.g72349 ⟨trivial, a72348, trivial⟩

theorem a72350 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1808.g72350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72351 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1808.g72351 ⟨a72350, a72349, a72347, trivial⟩

theorem a72352 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1808.g72352 ⟨a72351, trivial⟩

theorem a72353 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1808.g72353 ⟨trivial, a72352, trivial, a72346, trivial⟩

theorem a72354 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1808.g72354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72355 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1808.g72355 ⟨trivial, trivial, a72354, trivial⟩

theorem a72356 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1808.g72356 ⟨trivial, a72355, trivial⟩

theorem a72357 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1808.g72357 ⟨trivial, a72356, trivial, trivial, trivial, trivial, trivial⟩

theorem a72358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1808.g72358 ⟨a72357, trivial, trivial, trivial⟩

theorem a72359 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1808.g72359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72360 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1809.g72360 ⟨trivial, a72359, trivial⟩

theorem a72361 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1809.g72361 ⟨trivial, a72360, trivial, trivial, trivial, trivial, trivial⟩

theorem a72362 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1809.g72362 ⟨a72361, a72358, trivial⟩

theorem a72363 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1809.g72363 ⟨trivial, trivial, trivial, trivial⟩

theorem a72364 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1809.g72364 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72365 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1809.g72365 ⟨trivial, a72364, trivial⟩

theorem a72366 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1809.g72366 ⟨trivial, a72365, trivial, trivial⟩

theorem a72367 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1809.g72367 ⟨trivial, a72366, trivial⟩

theorem a72368 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1809.g72368 ⟨trivial, a72367, trivial, trivial, a72363, trivial⟩

theorem a72369 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1809.g72369 ⟨a72368, a72362, trivial⟩

theorem a72370 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1809.g72370 ⟨trivial, a72369, trivial⟩

theorem a72371 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1809.g72371 ⟨trivial, trivial, trivial, trivial⟩

theorem a72372 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1809.g72372 ⟨trivial, trivial, trivial⟩

theorem a72373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1809.g72373 ⟨trivial, a72372, trivial, trivial, trivial⟩

theorem a72374 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1809.g72374 ⟨trivial, a72373, trivial⟩

theorem a72375 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1809.g72375 ⟨trivial, a72374, trivial, trivial⟩

theorem a72376 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1809.g72376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1809.g72377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72378 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1809.g72378 ⟨trivial, a72377, trivial⟩

theorem a72379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1809.g72379 ⟨trivial, a72378, a72376, trivial⟩

theorem a72380 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1809.g72380 ⟨trivial, a72379, trivial⟩

theorem a72381 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1809.g72381 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72382 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1809.g72382 ⟨a72381, a72380, a72375, trivial⟩

theorem a72383 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1809.g72383 ⟨a72382, trivial⟩

theorem a72384 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1809.g72384 ⟨trivial, a72383, trivial, trivial, trivial, trivial, a72371, trivial⟩

theorem a72385 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1809.g72385 ⟨a72384, a72370, a72353, trivial, a72340, trivial⟩

theorem a72386 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1809.g72386 ⟨a72385, trivial, trivial⟩

theorem a72387 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1809.g72387 ⟨a72386, a72333, trivial⟩

theorem a72388 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1809.g72388 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72389 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1809.g72389 ⟨trivial, trivial, trivial, trivial, trivial, a72388, trivial⟩

theorem a72390 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1809.g72390 ⟨trivial, trivial, a72389, trivial⟩

theorem a72391 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1809.g72391 ⟨a72390, trivial⟩

theorem a72392 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1809.g72392 ⟨trivial, a72391, trivial, trivial, trivial, trivial⟩

theorem a72393 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1809.g72393 ⟨a72392, trivial, trivial, trivial⟩

theorem a72394 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1809.g72394 ⟨a72393, trivial, trivial⟩

theorem a72395 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1809.g72395 ⟨trivial, a72394, trivial⟩

theorem a72396 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1809.g72396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1809.g72397 ⟨a72396, trivial, trivial, trivial⟩

theorem a72398 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1809.g72398 ⟨a72397, a72395, trivial⟩

theorem a72399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1809.g72399 ⟨trivial, trivial, trivial, trivial⟩

theorem a72400 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1810.g72400 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72401 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1810.g72401 ⟨a72400, trivial, trivial, trivial⟩

theorem a72402 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1810.g72402 ⟨trivial, a72401, trivial⟩

theorem a72403 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1810.g72403 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72404 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1810.g72404 ⟨a72403, a72402, trivial⟩

theorem a72405 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1810.g72405 ⟨trivial, a72404, trivial⟩

theorem a72406 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1810.g72406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72407 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1810.g72407 ⟨a72406, a72405, trivial, trivial, a72399, trivial⟩

theorem a72408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1810.g72408 ⟨a72407, a72398, trivial⟩

theorem a72409 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1810.g72409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72410 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1810.g72410 ⟨trivial, trivial, a72409, trivial⟩

theorem a72411 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1810.g72411 ⟨a72410, trivial⟩

theorem a72412 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1810.g72412 ⟨trivial, a72411, trivial, trivial, trivial, trivial⟩

theorem a72413 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1810.g72413 ⟨a72412, trivial, trivial, trivial⟩

theorem a72414 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1810.g72414 ⟨a72413, trivial, trivial⟩

theorem a72415 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1810.g72415 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72416 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1810.g72416 ⟨trivial, a72415, trivial⟩

theorem a72417 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1810.g72417 ⟨trivial, a72416, trivial, trivial, trivial, trivial, trivial⟩

theorem a72418 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1810.g72418 ⟨a72417, trivial, trivial, trivial⟩

theorem a72419 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1810.g72419 ⟨a72418, a72414, trivial⟩

theorem a72420 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1810.g72420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72421 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1810.g72421 ⟨a72420, trivial, trivial, trivial⟩

theorem a72422 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1810.g72422 ⟨a72421, a72419, trivial⟩

theorem a72423 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1810.g72423 ⟨trivial, trivial, trivial, trivial⟩

theorem a72424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1810.g72424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72425 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1810.g72425 ⟨a72424, trivial, trivial⟩

theorem a72426 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1810.g72426 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72427 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1810.g72427 ⟨a72426, a72425, trivial⟩

theorem a72428 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1810.g72428 ⟨trivial, a72427, trivial⟩

theorem a72429 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1810.g72429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72430 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1810.g72430 ⟨a72429, a72428, trivial, trivial, a72423, trivial⟩

theorem a72431 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1810.g72431 ⟨a72430, a72422, trivial⟩

theorem a72432 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1810.g72432 ⟨trivial, a72431, trivial⟩

theorem a72433 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1810.g72433 ⟨trivial, trivial, trivial⟩

theorem a72434 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1810.g72434 ⟨trivial, a72433, trivial⟩

theorem a72435 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1810.g72435 ⟨trivial, a72434, trivial⟩

theorem a72436 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1810.g72436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72437 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1810.g72437 ⟨a72436, a72435, trivial, trivial⟩

theorem a72438 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1810.g72438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72439 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1810.g72439 ⟨trivial, trivial, trivial⟩

theorem a72440 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1811.g72440 ⟨trivial, trivial, trivial, trivial⟩

theorem a72441 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72441 ⟨trivial, a72440, trivial⟩

theorem a72442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72442 ⟨trivial, a72441, trivial⟩

theorem a72443 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72443 ⟨trivial, a72442, trivial⟩

theorem a72444 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1811.g72444 ⟨trivial, trivial, trivial, trivial⟩

theorem a72445 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72445 ⟨trivial, a72444, trivial⟩

theorem a72446 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1811.g72446 ⟨trivial, a72445, trivial, trivial, trivial, trivial, trivial⟩

theorem a72447 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1811.g72447 ⟨a72446, a72443, a72439, trivial⟩

theorem a72448 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72448 ⟨trivial, a72447, trivial⟩

theorem a72449 : GoodAt (mkPar 12 5) tab12 [3, 6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1811.g72449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72450 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1811.g72450 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72451 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1811.g72451 ⟨trivial, trivial, trivial, trivial⟩

theorem a72452 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72452 ⟨trivial, a72451, trivial⟩

theorem a72453 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1811.g72453 ⟨trivial, a72452, trivial, trivial, trivial⟩

theorem a72454 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72454 ⟨trivial, a72453, trivial⟩

theorem a72455 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 167 Block1811.g72455 ⟨trivial, a72454, trivial, a72450, a72449, trivial, trivial, trivial, trivial⟩

theorem a72456 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1811.g72456 ⟨a72455, a72448, trivial, a72438, trivial, trivial, a72437, trivial⟩

theorem a72457 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1811.g72457 ⟨a72456, a72432, trivial, trivial, a72408, trivial⟩

theorem a72458 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1811.g72458 ⟨a72457, a72387, trivial⟩

theorem a72459 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1811.g72459 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72460 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1811.g72460 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72461 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72461 ⟨trivial, a72460, trivial⟩

theorem a72462 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1811.g72462 ⟨trivial, a72461, trivial, a72459, trivial⟩

theorem a72463 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1811.g72463 ⟨trivial, trivial, a72462, trivial⟩

theorem a72464 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1811.g72464 ⟨a72463, trivial⟩

theorem a72465 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1811.g72465 ⟨a72464, trivial, trivial, trivial⟩

theorem a72466 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1811.g72466 ⟨a72465, trivial, trivial⟩

theorem a72467 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1811.g72467 ⟨a72466, trivial⟩

theorem a72468 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1811.g72468 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72469 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1811.g72469 ⟨trivial, a72468, trivial⟩

theorem a72470 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1811.g72470 ⟨trivial, a72469, trivial, trivial⟩

theorem a72471 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1811.g72471 ⟨a72470, trivial⟩

theorem a72472 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1811.g72472 ⟨trivial, a72471, trivial, trivial, trivial, trivial, trivial⟩

theorem a72473 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1811.g72473 ⟨a72472, trivial, trivial, trivial, trivial⟩

theorem a72474 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1811.g72474 ⟨a72473, trivial, trivial⟩

theorem a72475 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1811.g72475 ⟨a72474, a72467, trivial⟩

theorem a72476 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1811.g72476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1811.g72477 ⟨a72476, trivial, trivial, trivial, trivial, trivial⟩

theorem a72478 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1811.g72478 ⟨a72477, trivial, trivial⟩

theorem a72479 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1811.g72479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
