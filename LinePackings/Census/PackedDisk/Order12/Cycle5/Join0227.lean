module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0908
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0909
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0910
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0911
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0222
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0223
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0225
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0226

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a36320 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0908.g36320 ⟨trivial, trivial, trivial, a36319, trivial⟩

theorem a36321 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36321 ⟨trivial, a36320, trivial⟩

theorem a36322 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0908.g36322 ⟨trivial, trivial, trivial, trivial⟩

theorem a36323 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0908.g36323 ⟨trivial, trivial, trivial, trivial, a36322, trivial⟩

theorem a36324 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36324 ⟨trivial, a36323, trivial⟩

theorem a36325 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0908.g36325 ⟨trivial, a36324, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36326 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0908.g36326 ⟨a36325, a36321, trivial, trivial, a36317, trivial⟩

theorem a36327 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0908.g36327 ⟨trivial, trivial, trivial, trivial⟩

theorem a36328 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36328 ⟨trivial, a36327, trivial⟩

theorem a36329 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0908.g36329 ⟨trivial, a36328, trivial, trivial⟩

theorem a36330 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0908.g36330 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0908.g36331 ⟨a36330, a36329, trivial⟩

theorem a36332 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0908.g36332 ⟨a36331, trivial⟩

theorem a36333 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0908.g36333 ⟨trivial, a36332, trivial, trivial⟩

theorem a36334 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36334 ⟨trivial, a36333, trivial⟩

theorem a36335 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0908.g36335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36336 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0908.g36336 ⟨a36335, trivial, trivial, trivial⟩

theorem a36337 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0908.g36337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36338 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0908.g36338 ⟨a36337, trivial, trivial⟩

theorem a36339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36339 ⟨trivial, a36338, trivial⟩

theorem a36340 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36340 ⟨trivial, a36339, trivial⟩

theorem a36341 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0908.g36341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0908.g36342 ⟨a36341, a36340, trivial, trivial⟩

theorem a36343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36343 ⟨trivial, a36342, trivial⟩

theorem a36344 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0908.g36344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36345 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0908.g36345 ⟨a36344, a36343, a36336, trivial⟩

theorem a36346 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0908.g36346 ⟨trivial, trivial, trivial⟩

theorem a36347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36347 ⟨trivial, a36346, trivial⟩

theorem a36348 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36348 ⟨trivial, a36347, trivial⟩

theorem a36349 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0908.g36349 ⟨trivial, a36348, trivial, trivial⟩

theorem a36350 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0908.g36350 ⟨trivial, trivial, trivial, trivial⟩

theorem a36351 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36351 ⟨trivial, a36350, trivial⟩

theorem a36352 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0908.g36352 ⟨trivial, a36351, a36349, trivial⟩

theorem a36353 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36353 ⟨trivial, a36352, trivial⟩

theorem a36354 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0908.g36354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36355 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36355 ⟨trivial, a36354, trivial⟩

theorem a36356 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0908.g36356 ⟨trivial, a36355, trivial, trivial, trivial, trivial, trivial⟩

theorem a36357 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0908.g36357 ⟨a36356, a36353, a36345, trivial⟩

theorem a36358 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0908.g36358 ⟨trivial, a36357, trivial⟩

theorem a36359 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0908.g36359 ⟨trivial, trivial, trivial, trivial⟩

theorem a36360 : GoodAt (mkPar 12 5) tab12 [2, 2, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0909.g36360 ⟨a36359, trivial⟩

theorem a36361 : GoodAt (mkPar 12 5) tab12 [2, 5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0909.g36361 ⟨trivial, a36360, trivial, trivial, trivial⟩

theorem a36362 : GoodAt (mkPar 12 5) tab12 [5, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0909.g36362 ⟨a36361, a36358, trivial, trivial⟩

theorem a36363 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0909.g36363 ⟨trivial, trivial, trivial, trivial⟩

theorem a36364 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36364 ⟨trivial, a36363, trivial⟩

theorem a36365 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36365 ⟨trivial, a36364, trivial⟩

theorem a36366 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0909.g36366 ⟨trivial, a36365, trivial, trivial, trivial, trivial⟩

theorem a36367 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0909.g36367 ⟨a36366, trivial, trivial, trivial⟩

theorem a36368 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0909.g36368 ⟨trivial, trivial, trivial, trivial⟩

theorem a36369 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0909.g36369 ⟨trivial, trivial, a36368, trivial⟩

theorem a36370 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0909.g36370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36371 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0909.g36371 ⟨a36370, a36369, trivial⟩

theorem a36372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36372 ⟨trivial, a36371, trivial⟩

theorem a36373 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36373 ⟨trivial, a36372, trivial⟩

theorem a36374 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0909.g36374 ⟨trivial, trivial, trivial, trivial⟩

theorem a36375 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36375 ⟨trivial, a36374, trivial⟩

theorem a36376 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36376 ⟨trivial, a36375, trivial⟩

theorem a36377 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block0909.g36377 ⟨trivial, trivial, a36376, trivial, trivial, trivial, trivial⟩

theorem a36378 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0909.g36378 ⟨a36377, a36373, trivial, trivial⟩

theorem a36379 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36379 ⟨trivial, a36378, trivial⟩

theorem a36380 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0909.g36380 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36381 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36381 ⟨trivial, a36380, trivial⟩

theorem a36382 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0909.g36382 ⟨trivial, a36381, trivial, trivial, trivial, trivial, trivial⟩

theorem a36383 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0909.g36383 ⟨a36382, a36379, a36367, trivial⟩

theorem a36384 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0909.g36384 ⟨trivial, trivial, trivial⟩

theorem a36385 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0909.g36385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36386 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0909.g36386 ⟨a36385, trivial, trivial, trivial⟩

theorem a36387 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0909.g36387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36388 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0909.g36388 ⟨a36387, a36386, trivial⟩

theorem a36389 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36389 ⟨trivial, a36388, trivial⟩

theorem a36390 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0909.g36390 ⟨trivial, a36389, a36384, trivial⟩

theorem a36391 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0909.g36391 ⟨trivial, trivial, trivial⟩

theorem a36392 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0909.g36392 ⟨trivial, trivial, trivial, trivial⟩

theorem a36393 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36393 ⟨trivial, a36392, trivial⟩

theorem a36394 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0909.g36394 ⟨trivial, a36393, trivial, trivial⟩

theorem a36395 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0909.g36395 ⟨trivial, trivial, trivial⟩

theorem a36396 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0909.g36396 ⟨trivial, a36395, trivial⟩

theorem a36397 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block0909.g36397 ⟨trivial, a36396, a36394, trivial, trivial, trivial, a36391, trivial⟩

theorem a36398 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0909.g36398 ⟨a36397, a36390, trivial, trivial⟩

theorem a36399 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0909.g36399 ⟨trivial, trivial, trivial, trivial⟩

theorem a36400 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0910.g36400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36401 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0910.g36401 ⟨a36400, a36399, trivial⟩

theorem a36402 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36402 ⟨trivial, a36401, trivial⟩

theorem a36403 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36403 ⟨trivial, a36402, trivial⟩

theorem a36404 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0910.g36404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0910.g36405 ⟨a36404, a36403, trivial, trivial⟩

theorem a36406 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36406 ⟨trivial, a36405, trivial⟩

theorem a36407 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0910.g36407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36408 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0910.g36408 ⟨trivial, trivial, trivial, trivial, trivial, a36407, trivial⟩

theorem a36409 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0910.g36409 ⟨a36408, a36406, a36398, trivial⟩

theorem a36410 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36410 ⟨trivial, a36409, trivial⟩

theorem a36411 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0910.g36411 ⟨trivial, trivial, trivial, trivial⟩

theorem a36412 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0910.g36412 ⟨trivial, trivial, trivial, a36411, trivial⟩

theorem a36413 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0910.g36413 ⟨trivial, trivial, trivial, trivial⟩

theorem a36414 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36414 ⟨trivial, a36413, trivial⟩

theorem a36415 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36415 ⟨trivial, a36414, trivial⟩

theorem a36416 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0910.g36416 ⟨trivial, a36415, trivial, trivial, trivial⟩

theorem a36417 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0910.g36417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36418 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36418 ⟨trivial, a36417, trivial⟩

theorem a36419 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0910.g36419 ⟨trivial, a36418, trivial, a36416, trivial⟩

theorem a36420 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36420 ⟨trivial, a36419, trivial⟩

theorem a36421 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0910.g36421 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36422 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0910.g36422 ⟨a36421, a36420, trivial, trivial, trivial, trivial, a36412, trivial⟩

theorem a36423 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0910.g36423 ⟨a36422, a36410, trivial, a36383, trivial⟩

theorem a36424 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0910.g36424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36425 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36425 ⟨trivial, a36424, trivial⟩

theorem a36426 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0910.g36426 ⟨a36425, a36423, trivial⟩

theorem a36427 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0910.g36427 ⟨trivial, trivial, trivial, trivial⟩

theorem a36428 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36428 ⟨trivial, a36427, trivial⟩

theorem a36429 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0910.g36429 ⟨trivial, a36428, trivial, trivial, trivial, trivial⟩

theorem a36430 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0910.g36430 ⟨trivial, trivial, trivial, trivial⟩

theorem a36431 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0910.g36431 ⟨trivial, a36430, trivial, trivial⟩

theorem a36432 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0910.g36432 ⟨trivial, trivial, trivial, trivial, a36431, trivial⟩

theorem a36433 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36433 ⟨trivial, a36432, trivial⟩

theorem a36434 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0910.g36434 ⟨trivial, a36433, trivial, trivial, trivial, a36429, trivial⟩

theorem a36435 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0910.g36435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36436 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0910.g36436 ⟨trivial, a36435, trivial⟩

theorem a36437 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0910.g36437 ⟨trivial, a36436, trivial, trivial, trivial⟩

theorem a36438 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0910.g36438 ⟨trivial, trivial, trivial, trivial⟩

theorem a36439 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0910.g36439 ⟨trivial, a36438, trivial, trivial, trivial⟩

theorem a36440 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0911.g36440 ⟨trivial, trivial, trivial, trivial⟩

theorem a36441 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 12 Block0911.g36441 ⟨trivial, trivial, a36440, a36439, trivial⟩

theorem a36442 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0911.g36442 ⟨trivial, a36441, trivial⟩

theorem a36443 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0911.g36443 ⟨trivial, a36442, trivial, a36437, trivial⟩

theorem a36444 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0911.g36444 ⟨a36443, trivial⟩

theorem a36445 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0911.g36445 ⟨trivial, a36444, trivial, trivial⟩

theorem a36446 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0911.g36446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36447 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0911.g36447 ⟨trivial, trivial, trivial⟩

theorem a36448 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0911.g36448 ⟨trivial, a36447, trivial⟩

theorem a36449 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0911.g36449 ⟨trivial, a36448, trivial⟩

theorem a36450 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0911.g36450 ⟨trivial, a36449, trivial, trivial, trivial⟩

theorem a36451 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0911.g36451 ⟨trivial, a36450, trivial⟩

theorem a36452 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0911.g36452 ⟨trivial, a36451, trivial, a36446, trivial⟩

theorem a36453 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0911.g36453 ⟨trivial, trivial, trivial⟩

theorem a36454 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0911.g36454 ⟨trivial, a36453, trivial⟩

theorem a36455 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0911.g36455 ⟨trivial, a36454, trivial, trivial⟩

theorem a36456 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0911.g36456 ⟨trivial, a36455, trivial, trivial, trivial⟩

theorem a36457 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0911.g36457 ⟨trivial, trivial, trivial, trivial⟩

theorem a36458 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0911.g36458 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36459 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0911.g36459 ⟨trivial, a36458, trivial⟩

theorem a36460 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block0911.g36460 ⟨trivial, a36459, a36457, a36456, trivial⟩

theorem a36461 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0911.g36461 ⟨trivial, a36460, trivial⟩

theorem a36462 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0911.g36462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36463 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0911.g36463 ⟨a36462, a36461, trivial, trivial, a36452, trivial⟩

theorem a36464 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0911.g36464 ⟨trivial, a36463, trivial⟩

theorem a36465 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0911.g36465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36466 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0911.g36466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36467 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0911.g36467 ⟨a36466, trivial⟩

theorem a36468 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0911.g36468 ⟨a36467, trivial, trivial, trivial, trivial, trivial⟩

theorem a36469 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0911.g36469 ⟨a36468, trivial⟩

theorem a36470 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0911.g36470 ⟨a36469, trivial, trivial, trivial, trivial, trivial, trivial, a36465, trivial⟩

theorem a36471 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block0911.g36471 ⟨a36470, a36464, trivial, a36445, trivial, trivial, trivial, trivial, a36434, trivial⟩

theorem a36472 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block0911.g36472 ⟨a36471, a36426, trivial, a36362, a36334, trivial, trivial, trivial, a36326, trivial⟩

theorem a36473 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0911.g36473 ⟨a36472, a36311, trivial, a36202, trivial, trivial, trivial, a36179, trivial⟩

theorem a36474 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0911.g36474 ⟨a36473, a36091, trivial, trivial, a35835, trivial⟩

theorem a36475 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0911.g36475 ⟨a36474, a35583, trivial⟩

theorem a36476 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0911.g36476 ⟨trivial, trivial, trivial⟩

theorem a36477 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0911.g36477 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36478 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0911.g36478 ⟨a36477, trivial, trivial, trivial, a36476, trivial⟩

theorem a36479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0911.g36479 ⟨a36478, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
