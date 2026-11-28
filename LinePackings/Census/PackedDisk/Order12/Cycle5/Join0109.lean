module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0436
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0437
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0438
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0439
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0108

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a17440 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17440 ⟨trivial, a17439, trivial⟩

theorem a17441 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0436.g17441 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17442 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17442 ⟨trivial, a17441, trivial⟩

theorem a17443 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0436.g17443 ⟨trivial, a17442, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17444 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0436.g17444 ⟨a17443, a17440, trivial, trivial⟩

theorem a17445 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0436.g17445 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17446 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0436.g17446 ⟨a17445, a17444, trivial⟩

theorem a17447 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17447 ⟨trivial, a17446, trivial⟩

theorem a17448 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0436.g17448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17449 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0436.g17449 ⟨trivial, trivial, trivial, trivial⟩

theorem a17450 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17450 ⟨trivial, a17449, trivial⟩

theorem a17451 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0436.g17451 ⟨trivial, a17450, trivial, trivial, trivial⟩

theorem a17452 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0436.g17452 ⟨trivial, trivial, a17451, trivial⟩

theorem a17453 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17453 ⟨trivial, a17452, trivial⟩

theorem a17454 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0436.g17454 ⟨trivial, a17453, trivial, trivial, trivial, trivial, trivial, trivial, a17448, trivial⟩

theorem a17455 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0436.g17455 ⟨a17454, a17447, trivial, trivial, a17434, trivial⟩

theorem a17456 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0436.g17456 ⟨a17455, trivial, trivial⟩

theorem a17457 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0436.g17457 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17458 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0436.g17458 ⟨a17457, trivial, trivial⟩

theorem a17459 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0436.g17459 ⟨trivial, trivial, trivial⟩

theorem a17460 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0436.g17460 ⟨trivial, trivial, trivial, a17459, trivial⟩

theorem a17461 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0436.g17461 ⟨trivial, trivial, a17460, trivial⟩

theorem a17462 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0436.g17462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17463 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17463 ⟨trivial, a17462, trivial⟩

theorem a17464 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17464 ⟨trivial, a17463, trivial⟩

theorem a17465 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0436.g17465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17466 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0436.g17466 ⟨a17465, a17464, trivial, trivial, trivial, trivial, a17461, trivial⟩

theorem a17467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0436.g17467 ⟨a17466, a17458, trivial, trivial⟩

theorem a17468 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0436.g17468 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17469 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17469 ⟨trivial, a17468, trivial⟩

theorem a17470 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17470 ⟨trivial, a17469, trivial⟩

theorem a17471 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0436.g17471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17472 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0436.g17472 ⟨a17471, a17470, trivial, trivial, trivial⟩

theorem a17473 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17473 ⟨trivial, a17472, trivial⟩

theorem a17474 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17474 ⟨trivial, a17473, trivial⟩

theorem a17475 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0436.g17475 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17476 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0436.g17476 ⟨trivial, trivial, a17475, trivial⟩

theorem a17477 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0436.g17477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17476, trivial⟩

theorem a17478 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0436.g17478 ⟨a17477, trivial, trivial, trivial⟩

theorem a17479 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0436.g17479 ⟨trivial, a17478, trivial⟩

theorem a17480 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0437.g17480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17481 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17481 ⟨trivial, a17480, trivial⟩

theorem a17482 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17482 ⟨trivial, a17481, trivial⟩

theorem a17483 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0437.g17483 ⟨trivial, a17482, trivial, trivial, trivial⟩

theorem a17484 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0437.g17484 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17485 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17485 ⟨trivial, a17484, trivial⟩

theorem a17486 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17486 ⟨trivial, a17485, trivial⟩

theorem a17487 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0437.g17487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17488 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17488 ⟨trivial, a17487, trivial⟩

theorem a17489 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 158 Block0437.g17489 ⟨trivial, a17488, a17486, trivial, trivial, trivial, trivial, a17483, trivial⟩

theorem a17490 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0437.g17490 ⟨a17489, a17479, a17474, trivial, trivial, trivial, a17467, trivial⟩

theorem a17491 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0437.g17491 ⟨a17490, trivial, trivial⟩

theorem a17492 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0437.g17492 ⟨trivial, trivial, trivial⟩

theorem a17493 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0437.g17493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17494 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0437.g17494 ⟨trivial, trivial, a17493, trivial⟩

theorem a17495 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0437.g17495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17494, trivial⟩

theorem a17496 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0437.g17496 ⟨a17495, a17492, trivial, trivial⟩

theorem a17497 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17497 ⟨trivial, a17496, trivial⟩

theorem a17498 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0437.g17498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17499 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17499 ⟨trivial, a17498, trivial⟩

theorem a17500 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0437.g17500 ⟨trivial, a17499, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17501 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0437.g17501 ⟨a17500, a17497, trivial, trivial⟩

theorem a17502 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0437.g17502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17503 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0437.g17503 ⟨a17502, trivial, trivial, trivial⟩

theorem a17504 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17504 ⟨trivial, a17503, trivial⟩

theorem a17505 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0437.g17505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17506 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0437.g17506 ⟨a17505, a17504, trivial, trivial⟩

theorem a17507 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17507 ⟨trivial, a17506, trivial⟩

theorem a17508 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0437.g17508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17509 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0437.g17509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a17508, trivial⟩

theorem a17510 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0437.g17510 ⟨a17509, a17507, trivial, trivial, a17501, trivial⟩

theorem a17511 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0437.g17511 ⟨a17510, a17491, trivial⟩

theorem a17512 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0437.g17512 ⟨trivial, trivial, trivial⟩

theorem a17513 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0437.g17513 ⟨trivial, a17512, trivial⟩

theorem a17514 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0437.g17514 ⟨a17513, a17511, trivial⟩

theorem a17515 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0437.g17515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17516 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0437.g17516 ⟨a17515, trivial, trivial⟩

theorem a17517 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0437.g17517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17518 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0437.g17518 ⟨a17517, trivial, a17516, trivial⟩

theorem a17519 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0437.g17519 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17520 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0438.g17520 ⟨trivial, trivial, a17519, trivial⟩

theorem a17521 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0438.g17521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17520, trivial⟩

theorem a17522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0438.g17522 ⟨a17521, trivial, trivial, trivial⟩

theorem a17523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17523 ⟨trivial, a17522, trivial⟩

theorem a17524 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0438.g17524 ⟨trivial, trivial, trivial, trivial⟩

theorem a17525 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0438.g17525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17526 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17526 ⟨trivial, a17525, trivial⟩

theorem a17527 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0438.g17527 ⟨trivial, a17526, trivial, trivial, trivial, trivial, trivial, a17524, trivial⟩

theorem a17528 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0438.g17528 ⟨a17527, a17523, trivial, trivial⟩

theorem a17529 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0438.g17529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17530 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0438.g17530 ⟨a17529, trivial, trivial, trivial⟩

theorem a17531 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17531 ⟨trivial, a17530, trivial⟩

theorem a17532 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0438.g17532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17533 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0438.g17533 ⟨a17532, a17531, trivial, trivial⟩

theorem a17534 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17534 ⟨trivial, a17533, trivial⟩

theorem a17535 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0438.g17535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17536 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0438.g17536 ⟨trivial, trivial, trivial, trivial, trivial, a17535, trivial⟩

theorem a17537 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0438.g17537 ⟨a17536, a17534, a17528, trivial⟩

theorem a17538 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17538 ⟨trivial, a17537, trivial⟩

theorem a17539 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0438.g17539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17540 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0438.g17540 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0438.g17541 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17542 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17542 ⟨trivial, a17541, trivial⟩

theorem a17543 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0438.g17543 ⟨trivial, a17542, trivial, a17540, trivial⟩

theorem a17544 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17544 ⟨trivial, a17543, trivial⟩

theorem a17545 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0438.g17545 ⟨trivial, a17544, trivial, trivial, trivial, trivial, trivial, trivial, a17539, trivial⟩

theorem a17546 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0438.g17546 ⟨a17545, a17538, trivial, trivial, trivial, a17518, trivial⟩

theorem a17547 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0438.g17547 ⟨a17546, a17514, trivial, trivial⟩

theorem a17548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0438.g17548 ⟨trivial, trivial, trivial⟩

theorem a17549 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17549 ⟨trivial, a17548, trivial⟩

theorem a17550 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0438.g17550 ⟨trivial, a17549, trivial, trivial⟩

theorem a17551 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0438.g17551 ⟨a17550, trivial⟩

theorem a17552 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0438.g17552 ⟨a17551, a17547, trivial⟩

theorem a17553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0438.g17553 ⟨trivial, trivial, trivial, trivial⟩

theorem a17554 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0438.g17554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17555 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17555 ⟨trivial, a17554, trivial⟩

theorem a17556 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0438.g17556 ⟨trivial, a17555, trivial⟩

theorem a17557 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0438.g17557 ⟨trivial, trivial, a17556, trivial, trivial, trivial, a17553, trivial⟩

theorem a17558 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0438.g17558 ⟨a17557, trivial, trivial⟩

theorem a17559 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0438.g17559 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17560 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0439.g17560 ⟨a17559, a17558, trivial⟩

theorem a17561 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0439.g17561 ⟨trivial, a17560, trivial⟩

theorem a17562 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0439.g17562 ⟨trivial, trivial, trivial, trivial⟩

theorem a17563 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0439.g17563 ⟨trivial, trivial, a17562, trivial⟩

theorem a17564 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0439.g17564 ⟨trivial, a17563, trivial⟩

theorem a17565 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0439.g17565 ⟨trivial, a17564, trivial, trivial, trivial, trivial, trivial⟩

theorem a17566 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0439.g17566 ⟨a17565, a17561, trivial, trivial⟩

theorem a17567 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0439.g17567 ⟨trivial, trivial, trivial, trivial⟩

theorem a17568 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0439.g17568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0439.g17569 ⟨a17568, a17567, trivial, trivial⟩

theorem a17570 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0439.g17570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17571 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0439.g17571 ⟨a17570, trivial, a17569, trivial⟩

theorem a17572 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0439.g17572 ⟨trivial, a17571, trivial⟩

theorem a17573 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0439.g17573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17574 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0439.g17574 ⟨trivial, a17573, trivial⟩

theorem a17575 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0439.g17575 ⟨trivial, a17574, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17576 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0439.g17576 ⟨a17575, a17572, trivial, trivial, trivial⟩

theorem a17577 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0439.g17577 ⟨a17576, trivial⟩

theorem a17578 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0439.g17578 ⟨trivial, trivial, trivial⟩

theorem a17579 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0439.g17579 ⟨trivial, trivial, a17578, trivial⟩

theorem a17580 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0439.g17580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17581 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0439.g17581 ⟨a17580, trivial, trivial, trivial, trivial⟩

theorem a17582 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0439.g17582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17583 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0439.g17583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17582, trivial⟩

theorem a17584 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0439.g17584 ⟨a17583, trivial, trivial, trivial, trivial⟩

theorem a17585 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0439.g17585 ⟨trivial, a17584, trivial⟩

theorem a17586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0439.g17586 ⟨trivial, a17585, a17581, trivial⟩

theorem a17587 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0439.g17587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17588 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0439.g17588 ⟨a17587, trivial, trivial, trivial, trivial⟩

theorem a17589 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0439.g17589 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17590 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0439.g17590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17591 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0439.g17591 ⟨trivial, a17590, trivial⟩

theorem a17592 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0439.g17592 ⟨trivial, a17591, a17589, trivial⟩

theorem a17593 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0439.g17593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17594 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0439.g17594 ⟨trivial, a17593, trivial⟩

theorem a17595 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0439.g17595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17596 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0439.g17596 ⟨a17595, a17594, a17592, trivial, trivial, trivial, trivial, a17588, trivial⟩

theorem a17597 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0439.g17597 ⟨a17596, a17586, trivial, trivial⟩

theorem a17598 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0439.g17598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17599 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0439.g17599 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
