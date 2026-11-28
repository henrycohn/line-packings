module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2584
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2585
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2586
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2587
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0643
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0644
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0645

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a103360 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2584.g103360 ⟨trivial, a103359, trivial, a103357, trivial⟩

theorem a103361 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2584.g103361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103362 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103362 ⟨trivial, a103361, trivial⟩

theorem a103363 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2584.g103363 ⟨trivial, a103362, trivial, a103360, trivial, trivial⟩

theorem a103364 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2584.g103364 ⟨trivial, trivial, trivial, trivial⟩

theorem a103365 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2584.g103365 ⟨trivial, a103364, trivial, trivial, trivial⟩

theorem a103366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2584.g103366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103367 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103367 ⟨trivial, a103366, trivial⟩

theorem a103368 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103368 ⟨trivial, a103367, trivial⟩

theorem a103369 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103369 ⟨trivial, a103368, trivial⟩

theorem a103370 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2584.g103370 ⟨trivial, a103369, trivial, trivial⟩

theorem a103371 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2584.g103371 ⟨trivial, a103370, trivial, trivial, trivial⟩

theorem a103372 : GoodAt (mkPar 12 5) tab12 [2, 4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103372 ⟨trivial, a103371, trivial⟩

theorem a103373 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2584.g103373 ⟨trivial, a103372, trivial, a103365, trivial⟩

theorem a103374 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2584.g103374 ⟨trivial, trivial, trivial⟩

theorem a103375 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2584.g103375 ⟨trivial, trivial, trivial⟩

theorem a103376 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2584.g103376 ⟨trivial, trivial, trivial⟩

theorem a103377 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103377 ⟨trivial, a103376, trivial⟩

theorem a103378 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103378 ⟨trivial, a103377, trivial⟩

theorem a103379 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2584.g103379 ⟨trivial, a103378, trivial, a103375, trivial⟩

theorem a103380 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2584.g103380 ⟨trivial, trivial, a103379, trivial, trivial⟩

theorem a103381 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2584.g103381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103382 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2584.g103382 ⟨a103381, a103380, trivial, a103374, trivial⟩

theorem a103383 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103383 ⟨trivial, a103382, trivial⟩

theorem a103384 : GoodAt (mkPar 12 5) tab12 [6, 0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2584.g103384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103385 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2584.g103385 ⟨a103384, a103383, a103373, a103363, trivial, trivial, a103356, trivial⟩

theorem a103386 : GoodAt (mkPar 12 5) tab12 [5, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2584.g103386 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103387 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2584.g103387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103388 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2584.g103388 ⟨trivial, trivial, a103387, trivial⟩

theorem a103389 : GoodAt (mkPar 12 5) tab12 [6, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2584.g103389 ⟨trivial, trivial, a103388, trivial, trivial⟩

theorem a103390 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2584.g103390 ⟨trivial, trivial, trivial⟩

theorem a103391 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103391 ⟨trivial, a103390, trivial⟩

theorem a103392 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103392 ⟨trivial, a103391, trivial⟩

theorem a103393 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2584.g103393 ⟨trivial, a103392, trivial, trivial, trivial⟩

theorem a103394 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2584.g103394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103395 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2584.g103395 ⟨trivial, a103394, trivial⟩

theorem a103396 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2584.g103396 ⟨trivial, a103395, trivial, trivial, trivial, a103393, trivial⟩

theorem a103397 : GoodAt (mkPar 12 5) tab12 [7, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2584.g103397 ⟨trivial, trivial, a103396, trivial⟩

theorem a103398 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2584.g103398 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103399 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2584.g103399 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2585.g103400 ⟨trivial, trivial, trivial, a103399, trivial⟩

theorem a103401 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103401 ⟨trivial, a103400, trivial⟩

theorem a103402 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2585.g103402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103403 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2585.g103403 ⟨a103402, a103401, trivial⟩

theorem a103404 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103404 ⟨trivial, a103403, trivial⟩

theorem a103405 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2585.g103405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103406 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2585.g103406 ⟨a103405, a103404, a103398, trivial, trivial, trivial⟩

theorem a103407 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2585.g103407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103408 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2585.g103408 ⟨trivial, trivial, trivial, trivial⟩

theorem a103409 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2585.g103409 ⟨trivial, a103408, trivial, trivial, trivial⟩

theorem a103410 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2585.g103410 ⟨trivial, trivial, a103409, trivial⟩

theorem a103411 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2585.g103411 ⟨trivial, trivial, trivial⟩

theorem a103412 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2585.g103412 ⟨trivial, trivial, trivial⟩

theorem a103413 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 2, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2585.g103413 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103414 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 2, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103414 ⟨trivial, a103413, trivial⟩

theorem a103415 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103415 ⟨trivial, a103414, trivial⟩

theorem a103416 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103416 ⟨trivial, a103415, trivial⟩

theorem a103417 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2585.g103417 ⟨trivial, a103416, a103412, trivial⟩

theorem a103418 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2585.g103418 ⟨trivial, trivial, a103417, trivial, trivial⟩

theorem a103419 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2585.g103419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103420 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103420 ⟨trivial, a103419, trivial⟩

theorem a103421 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2585.g103421 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103422 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2585.g103422 ⟨a103421, a103420, trivial⟩

theorem a103423 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103423 ⟨trivial, a103422, trivial⟩

theorem a103424 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2585.g103424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103425 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2585.g103425 ⟨a103424, a103423, a103418, trivial, a103411, trivial⟩

theorem a103426 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103426 ⟨trivial, a103425, trivial⟩

theorem a103427 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2585.g103427 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103428 : GoodAt (mkPar 12 5) tab12 [8, 6, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2585.g103428 ⟨a103427, trivial⟩

theorem a103429 : GoodAt (mkPar 12 5) tab12 [6, 0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block2585.g103429 ⟨a103428, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103430 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2585.g103430 ⟨a103429, a103426, a103410, a103407, trivial, trivial, a103406, trivial⟩

theorem a103431 : GoodAt (mkPar 12 5) tab12 [8, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2585.g103431 ⟨trivial, a103430, trivial⟩

theorem a103432 : GoodAt (mkPar 12 5) tab12 [0, 9, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2585.g103432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103433 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 10, 9, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2585.g103433 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103434 : GoodAt (mkPar 12 5) tab12 [6, 0, 10, 9, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2585.g103434 ⟨a103433, trivial⟩

theorem a103435 : GoodAt (mkPar 12 5) tab12 [0, 10, 9, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2585.g103435 ⟨a103434, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103436 : GoodAt (mkPar 12 5) tab12 [10, 9, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2585.g103436 ⟨a103435, trivial⟩

theorem a103437 : GoodAt (mkPar 12 5) tab12 [9, 6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 11 1022 Block2585.g103437 ⟨a103436, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a103432, trivial⟩

theorem a103438 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 30 Block2585.g103438 ⟨a103437, a103431, a103397, a103389, a103386, trivial, trivial, trivial, trivial, a103385, trivial⟩

theorem a103439 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 0 Block2585.g103439 ⟨a103438, a103349, a103052, a103027, a103018, a103017, a103016, trivial⟩

theorem a103440 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2586.g103440 ⟨trivial, trivial, trivial⟩

theorem a103441 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2586.g103441 ⟨trivial, trivial, trivial, trivial⟩

theorem a103442 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2586.g103442 ⟨trivial, trivial, a103441, trivial, trivial⟩

theorem a103443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2586.g103443 ⟨a103442, a103440, trivial⟩

theorem a103444 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2586.g103444 ⟨trivial, trivial, trivial, trivial⟩

theorem a103445 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2586.g103445 ⟨a103444, trivial, trivial⟩

theorem a103446 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2586.g103446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2586.g103447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103448 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2586.g103448 ⟨trivial, trivial, a103447, trivial⟩

theorem a103449 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2586.g103449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103450 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2586.g103450 ⟨a103449, a103448, trivial, trivial⟩

theorem a103451 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2586.g103451 ⟨trivial, a103450, trivial⟩

theorem a103452 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2586.g103452 ⟨trivial, a103451, trivial, a103446, trivial, trivial⟩

theorem a103453 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2586.g103453 ⟨a103452, a103445, a103443, trivial⟩

theorem a103454 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2586.g103454 ⟨trivial, trivial, trivial⟩

theorem a103455 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2586.g103455 ⟨trivial, trivial, a103454, trivial⟩

theorem a103456 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2586.g103456 ⟨trivial, trivial, trivial⟩

theorem a103457 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2586.g103457 ⟨trivial, a103456, trivial⟩

theorem a103458 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2586.g103458 ⟨trivial, a103457, a103455, trivial, trivial⟩

theorem a103459 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2586.g103459 ⟨trivial, trivial, trivial⟩

theorem a103460 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2586.g103460 ⟨trivial, a103459, trivial⟩

theorem a103461 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2586.g103461 ⟨trivial, a103460, trivial, trivial⟩

theorem a103462 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2586.g103462 ⟨trivial, a103461, trivial, trivial, trivial, trivial, trivial⟩

theorem a103463 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2586.g103463 ⟨a103462, trivial, trivial⟩

theorem a103464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2586.g103464 ⟨trivial, trivial, trivial, trivial⟩

theorem a103465 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2586.g103465 ⟨trivial, trivial, trivial, trivial, trivial, a103464, trivial⟩

theorem a103466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2586.g103466 ⟨a103465, a103463, trivial⟩

theorem a103467 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2586.g103467 ⟨trivial, trivial, trivial, trivial⟩

theorem a103468 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2586.g103468 ⟨trivial, trivial, a103467, trivial⟩

theorem a103469 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2586.g103469 ⟨trivial, a103468, trivial⟩

theorem a103470 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2586.g103470 ⟨a103469, trivial⟩

theorem a103471 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2586.g103471 ⟨trivial, trivial, trivial, trivial⟩

theorem a103472 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2586.g103472 ⟨trivial, trivial, a103471, trivial⟩

theorem a103473 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2586.g103473 ⟨trivial, trivial, trivial, trivial⟩

theorem a103474 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2586.g103474 ⟨trivial, trivial, a103473, trivial⟩

theorem a103475 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2586.g103475 ⟨trivial, a103474, trivial⟩

theorem a103476 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2586.g103476 ⟨trivial, a103475, a103472, trivial⟩

theorem a103477 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2586.g103477 ⟨a103476, a103470, a103466, trivial⟩

theorem a103478 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2586.g103478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2586.g103479 ⟨a103478, trivial, trivial, trivial⟩

theorem a103480 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2587.g103480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103481 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2587.g103481 ⟨a103480, trivial, trivial, trivial, trivial⟩

theorem a103482 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2587.g103482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2587.g103483 ⟨trivial, a103482, trivial⟩

theorem a103484 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2587.g103484 ⟨trivial, a103483, trivial⟩

theorem a103485 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2587.g103485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103486 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2587.g103486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a103485, trivial⟩

theorem a103487 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2587.g103487 ⟨a103486, a103484, a103481, trivial⟩

theorem a103488 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2587.g103488 ⟨trivial, trivial, trivial, trivial⟩

theorem a103489 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2587.g103489 ⟨a103488, trivial, a103487, trivial⟩

theorem a103490 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2587.g103490 ⟨trivial, trivial, trivial, trivial⟩

theorem a103491 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2587.g103491 ⟨trivial, trivial, a103490, trivial, trivial⟩

theorem a103492 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2587.g103492 ⟨a103491, a103489, a103479, trivial⟩

theorem a103493 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2587.g103493 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103494 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2587.g103494 ⟨trivial, trivial, trivial, trivial⟩

theorem a103495 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2587.g103495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103496 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2587.g103496 ⟨a103495, a103494, a103493, trivial⟩

theorem a103497 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2587.g103497 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103498 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2587.g103498 ⟨trivial, trivial, trivial, trivial⟩

theorem a103499 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2587.g103499 ⟨trivial, trivial, a103498, a103497, trivial⟩

theorem a103500 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2587.g103500 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103501 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2587.g103501 ⟨trivial, a103500, trivial⟩

theorem a103502 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2587.g103502 ⟨trivial, a103501, trivial, trivial, trivial⟩

theorem a103503 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2587.g103503 ⟨trivial, trivial, a103502, trivial⟩

theorem a103504 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2587.g103504 ⟨trivial, trivial, trivial⟩

theorem a103505 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2587.g103505 ⟨trivial, a103504, trivial⟩

theorem a103506 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2587.g103506 ⟨trivial, a103505, a103503, trivial, trivial⟩

theorem a103507 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2587.g103507 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103508 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2587.g103508 ⟨trivial, trivial, a103507, trivial⟩

theorem a103509 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2587.g103509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103510 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2587.g103510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103511 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2587.g103511 ⟨a103510, trivial, a103509, trivial⟩

theorem a103512 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2587.g103512 ⟨trivial, a103511, trivial⟩

theorem a103513 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2587.g103513 ⟨trivial, a103512, a103508, trivial⟩

theorem a103514 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2587.g103514 ⟨trivial, trivial, trivial, trivial⟩

theorem a103515 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2587.g103515 ⟨trivial, trivial, trivial⟩

theorem a103516 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2587.g103516 ⟨trivial, a103515, trivial, trivial, trivial, trivial, trivial, a103514, trivial⟩

theorem a103517 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2587.g103517 ⟨a103516, a103513, a103506, a103499, trivial, trivial, a103496, trivial⟩

theorem a103518 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2587.g103518 ⟨a103517, a103492, trivial, trivial⟩

theorem a103519 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2587.g103519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
