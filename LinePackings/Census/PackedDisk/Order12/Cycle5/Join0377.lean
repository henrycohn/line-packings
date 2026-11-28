module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1508
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1509
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1510
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1511
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0376

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a60320 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1508.g60320 ⟨a60319, a60314, trivial, trivial, trivial, trivial, trivial, a60308, trivial⟩

theorem a60321 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1508.g60321 ⟨a60320, a60303, a60279, trivial, trivial, a60278, trivial⟩

theorem a60322 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1508.g60322 ⟨a60321, a60251, a60213, trivial⟩

theorem a60323 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1508.g60323 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1508.g60324 ⟨a60323, trivial, trivial⟩

theorem a60325 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1508.g60325 ⟨trivial, trivial, trivial⟩

theorem a60326 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1508.g60326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60327 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1508.g60327 ⟨a60326, a60325, a60324, trivial⟩

theorem a60328 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1508.g60328 ⟨trivial, a60327, trivial⟩

theorem a60329 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1508.g60329 ⟨a60328, a60322, trivial⟩

theorem a60330 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1508.g60330 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60331 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1508.g60331 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60332 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1508.g60332 ⟨a60331, a60330, trivial⟩

theorem a60333 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1508.g60333 ⟨a60332, trivial⟩

theorem a60334 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1508.g60334 ⟨trivial, a60333, trivial⟩

theorem a60335 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1508.g60335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60336 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1508.g60336 ⟨trivial, a60335, trivial⟩

theorem a60337 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1508.g60337 ⟨a60336, trivial⟩

theorem a60338 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1508.g60338 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60339 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1508.g60339 ⟨trivial, a60338, trivial⟩

theorem a60340 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1508.g60340 ⟨a60339, trivial⟩

theorem a60341 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1508.g60341 ⟨a60340, a60337, trivial, trivial, trivial⟩

theorem a60342 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1508.g60342 ⟨a60341, a60334, trivial, trivial⟩

theorem a60343 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1508.g60343 ⟨trivial, trivial, trivial, trivial⟩

theorem a60344 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1508.g60344 ⟨trivial, a60343, trivial⟩

theorem a60345 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1508.g60345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60346 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1508.g60346 ⟨a60345, a60344, trivial, trivial, trivial, trivial⟩

theorem a60347 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1508.g60347 ⟨a60346, trivial⟩

theorem a60348 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1508.g60348 ⟨trivial, a60347, trivial⟩

theorem a60349 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1508.g60349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60350 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1508.g60350 ⟨a60349, trivial⟩

theorem a60351 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1508.g60351 ⟨trivial, a60350, trivial, trivial, trivial, trivial⟩

theorem a60352 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1508.g60352 ⟨a60351, a60348, trivial, trivial, trivial⟩

theorem a60353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1508.g60353 ⟨a60352, a60342, trivial⟩

theorem a60354 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1508.g60354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60355 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1508.g60355 ⟨trivial, a60354, trivial⟩

theorem a60356 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1508.g60356 ⟨trivial, a60355, trivial, trivial, trivial⟩

theorem a60357 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1508.g60357 ⟨a60356, trivial⟩

theorem a60358 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1508.g60358 ⟨trivial, a60357, trivial⟩

theorem a60359 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1508.g60359 ⟨trivial, a60358, trivial, trivial, trivial, trivial, trivial⟩

theorem a60360 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1509.g60360 ⟨a60359, trivial, trivial, trivial⟩

theorem a60361 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1509.g60361 ⟨a60360, a60353, trivial⟩

theorem a60362 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1509.g60362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60363 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1509.g60363 ⟨a60362, trivial, trivial, trivial, trivial⟩

theorem a60364 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1509.g60364 ⟨a60363, a60361, trivial⟩

theorem a60365 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1509.g60365 ⟨trivial, trivial, trivial⟩

theorem a60366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1509.g60366 ⟨trivial, trivial, a60365, trivial⟩

theorem a60367 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1509.g60367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60368 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1509.g60368 ⟨a60367, trivial, trivial, trivial, a60366, trivial⟩

theorem a60369 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1509.g60369 ⟨a60368, a60364, trivial⟩

theorem a60370 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1509.g60370 ⟨trivial, trivial, trivial⟩

theorem a60371 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60371 ⟨trivial, a60370, trivial⟩

theorem a60372 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60372 ⟨trivial, a60371, trivial⟩

theorem a60373 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60373 ⟨trivial, a60372, trivial⟩

theorem a60374 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1509.g60374 ⟨a60373, a60369, trivial⟩

theorem a60375 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1509.g60375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60376 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1509.g60376 ⟨trivial, trivial, trivial, a60375, trivial⟩

theorem a60377 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1509.g60377 ⟨a60376, trivial⟩

theorem a60378 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1509.g60378 ⟨trivial, a60377, trivial, trivial, trivial, trivial⟩

theorem a60379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1509.g60379 ⟨a60378, trivial, trivial, trivial⟩

theorem a60380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60380 ⟨trivial, a60379, trivial⟩

theorem a60381 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60381 ⟨trivial, a60380, trivial⟩

theorem a60382 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60382 ⟨trivial, a60381, trivial⟩

theorem a60383 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60383 ⟨trivial, a60382, trivial⟩

theorem a60384 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1509.g60384 ⟨trivial, trivial, trivial, trivial⟩

theorem a60385 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1509.g60385 ⟨a60384, trivial⟩

theorem a60386 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1509.g60386 ⟨trivial, a60385, trivial, trivial, trivial, trivial⟩

theorem a60387 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1509.g60387 ⟨a60386, trivial, trivial, trivial⟩

theorem a60388 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60388 ⟨trivial, a60387, trivial⟩

theorem a60389 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60389 ⟨trivial, a60388, trivial⟩

theorem a60390 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60390 ⟨trivial, a60389, trivial⟩

theorem a60391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1509.g60391 ⟨trivial, trivial, trivial⟩

theorem a60392 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60392 ⟨trivial, a60391, trivial⟩

theorem a60393 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1509.g60393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60394 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1509.g60394 ⟨a60393, a60392, a60390, trivial⟩

theorem a60395 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60395 ⟨trivial, a60394, trivial⟩

theorem a60396 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1509.g60396 ⟨trivial, trivial, trivial, trivial⟩

theorem a60397 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1509.g60397 ⟨trivial, trivial, trivial, a60396, trivial⟩

theorem a60398 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1509.g60398 ⟨trivial, a60397, trivial⟩

theorem a60399 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1509.g60399 ⟨trivial, a60398, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60400 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1510.g60400 ⟨a60399, a60395, trivial, trivial, trivial, a60383, trivial⟩

theorem a60401 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1510.g60401 ⟨a60400, a60374, trivial, trivial⟩

theorem a60402 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1510.g60402 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60403 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1510.g60403 ⟨a60402, trivial, trivial⟩

theorem a60404 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1510.g60404 ⟨trivial, trivial, a60403, trivial⟩

theorem a60405 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1510.g60405 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60406 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60406 ⟨trivial, a60405, trivial⟩

theorem a60407 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1510.g60407 ⟨a60406, trivial⟩

theorem a60408 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1510.g60408 ⟨a60407, trivial, trivial, trivial⟩

theorem a60409 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1510.g60409 ⟨a60408, trivial, trivial⟩

theorem a60410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60410 ⟨trivial, a60409, trivial⟩

theorem a60411 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1510.g60411 ⟨trivial, trivial, trivial, trivial⟩

theorem a60412 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1510.g60412 ⟨a60411, trivial⟩

theorem a60413 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60413 ⟨trivial, a60412, trivial⟩

theorem a60414 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1510.g60414 ⟨trivial, a60413, trivial, trivial, trivial, trivial, trivial⟩

theorem a60415 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1510.g60415 ⟨a60414, trivial, trivial, trivial⟩

theorem a60416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1510.g60416 ⟨a60415, a60410, trivial⟩

theorem a60417 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1510.g60417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60418 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1510.g60418 ⟨a60417, a60416, trivial⟩

theorem a60419 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1510.g60419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60420 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1510.g60420 ⟨a60419, trivial, trivial, trivial, trivial, trivial⟩

theorem a60421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1510.g60421 ⟨a60420, a60418, trivial⟩

theorem a60422 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60422 ⟨trivial, a60421, trivial⟩

theorem a60423 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1510.g60423 ⟨trivial, trivial, trivial⟩

theorem a60424 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60424 ⟨trivial, a60423, trivial⟩

theorem a60425 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60425 ⟨trivial, a60424, trivial⟩

theorem a60426 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1510.g60426 ⟨trivial, a60425, trivial, trivial⟩

theorem a60427 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1510.g60427 ⟨trivial, trivial, trivial⟩

theorem a60428 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60428 ⟨trivial, a60427, trivial⟩

theorem a60429 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1510.g60429 ⟨trivial, trivial, a60428, trivial⟩

theorem a60430 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60430 ⟨trivial, a60429, trivial⟩

theorem a60431 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1510.g60431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60432 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 7 Block1510.g60432 ⟨a60431, a60430, a60426, trivial, trivial, trivial, trivial⟩

theorem a60433 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1510.g60433 ⟨a60432, a60422, trivial, trivial⟩

theorem a60434 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60434 ⟨trivial, a60433, trivial⟩

theorem a60435 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1510.g60435 ⟨trivial, trivial, trivial⟩

theorem a60436 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60436 ⟨trivial, a60435, trivial⟩

theorem a60437 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60437 ⟨trivial, a60436, trivial⟩

theorem a60438 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1510.g60438 ⟨trivial, a60437, trivial⟩

theorem a60439 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1510.g60439 ⟨trivial, a60438, trivial, trivial, trivial⟩

theorem a60440 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1511.g60440 ⟨trivial, trivial, trivial⟩

theorem a60441 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60441 ⟨trivial, a60440, trivial⟩

theorem a60442 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60442 ⟨trivial, a60441, trivial⟩

theorem a60443 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60443 ⟨trivial, a60442, trivial⟩

theorem a60444 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60444 ⟨trivial, a60443, trivial⟩

theorem a60445 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1511.g60445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60446 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1511.g60446 ⟨a60445, a60444, a60439, trivial, trivial⟩

theorem a60447 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1511.g60447 ⟨trivial, trivial, trivial⟩

theorem a60448 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60448 ⟨trivial, a60447, trivial⟩

theorem a60449 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60449 ⟨trivial, a60448, trivial⟩

theorem a60450 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1511.g60450 ⟨trivial, trivial, a60449, trivial⟩

theorem a60451 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60451 ⟨trivial, a60450, trivial⟩

theorem a60452 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1511.g60452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60453 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1511.g60453 ⟨a60452, a60451, trivial, trivial, trivial⟩

theorem a60454 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60454 ⟨trivial, a60453, trivial⟩

theorem a60455 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1511.g60455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60456 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1511.g60456 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60457 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60457 ⟨trivial, a60456, trivial⟩

theorem a60458 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 766 Block1511.g60458 ⟨trivial, a60457, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a60455, trivial⟩

theorem a60459 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1511.g60459 ⟨a60458, a60454, trivial, trivial, trivial, trivial, trivial, a60446, trivial⟩

theorem a60460 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1511.g60460 ⟨a60459, a60434, a60404, a60401, trivial⟩

theorem a60461 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1511.g60461 ⟨trivial, trivial, trivial, trivial⟩

theorem a60462 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1511.g60462 ⟨a60461, trivial, trivial⟩

theorem a60463 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1511.g60463 ⟨trivial, trivial, trivial⟩

theorem a60464 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1511.g60464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60465 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1511.g60465 ⟨a60464, trivial, trivial, trivial, a60463, trivial⟩

theorem a60466 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1511.g60466 ⟨a60465, trivial, trivial⟩

theorem a60467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1511.g60467 ⟨trivial, trivial, trivial, trivial⟩

theorem a60468 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1511.g60468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60469 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1511.g60469 ⟨a60468, trivial, trivial, trivial, a60467, trivial⟩

theorem a60470 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1511.g60470 ⟨a60469, a60466, trivial⟩

theorem a60471 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60471 ⟨trivial, a60470, trivial⟩

theorem a60472 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1511.g60472 ⟨trivial, trivial, trivial⟩

theorem a60473 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60473 ⟨trivial, a60472, trivial⟩

theorem a60474 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1511.g60474 ⟨trivial, trivial, trivial⟩

theorem a60475 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1511.g60475 ⟨trivial, trivial, a60474, trivial⟩

theorem a60476 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1511.g60476 ⟨trivial, a60475, trivial⟩

theorem a60477 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1511.g60477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60478 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1511.g60478 ⟨a60477, a60476, trivial, trivial, trivial, a60473, trivial⟩

theorem a60479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1511.g60479 ⟨a60478, a60471, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
