module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0536
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0537
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0538
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0539
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0132
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0133

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a21440 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0536.g21440 ⟨a21439, a21380, trivial, trivial, a21343, trivial⟩

theorem a21441 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0536.g21441 ⟨a21440, a21266, trivial⟩

theorem a21442 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0536.g21442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21443 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0536.g21443 ⟨a21442, trivial, trivial⟩

theorem a21444 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0536.g21444 ⟨trivial, trivial, trivial, trivial⟩

theorem a21445 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0536.g21445 ⟨trivial, a21444, trivial⟩

theorem a21446 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0536.g21446 ⟨trivial, a21445, trivial⟩

theorem a21447 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0536.g21447 ⟨trivial, trivial, trivial⟩

theorem a21448 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0536.g21448 ⟨a21447, trivial⟩

theorem a21449 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0536.g21449 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21450 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0536.g21450 ⟨a21449, a21448, a21446, trivial, a21443, trivial⟩

theorem a21451 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0536.g21451 ⟨a21450, trivial, trivial⟩

theorem a21452 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0536.g21452 ⟨trivial, trivial, trivial⟩

theorem a21453 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0536.g21453 ⟨trivial, a21452, trivial⟩

theorem a21454 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0536.g21454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21455 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0536.g21455 ⟨a21454, a21453, trivial, trivial⟩

theorem a21456 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0536.g21456 ⟨trivial, trivial, trivial, trivial⟩

theorem a21457 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0536.g21457 ⟨a21456, trivial⟩

theorem a21458 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0536.g21458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21459 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0536.g21459 ⟨a21458, a21457, trivial, trivial, a21455, trivial⟩

theorem a21460 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0536.g21460 ⟨a21459, a21451, trivial⟩

theorem a21461 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0536.g21461 ⟨trivial, a21460, trivial⟩

theorem a21462 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0536.g21462 ⟨a21461, a21441, trivial⟩

theorem a21463 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0536.g21463 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21464 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0536.g21464 ⟨trivial, a21463, trivial⟩

theorem a21465 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0536.g21465 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21466 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0536.g21466 ⟨a21465, a21464, trivial, trivial, trivial⟩

theorem a21467 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0536.g21467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21468 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0536.g21468 ⟨a21467, trivial, a21466, trivial⟩

theorem a21469 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0536.g21469 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21470 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0536.g21470 ⟨a21469, trivial, trivial⟩

theorem a21471 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0536.g21471 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21472 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0536.g21472 ⟨a21471, a21470, a21468, trivial⟩

theorem a21473 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0536.g21473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21474 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0536.g21474 ⟨trivial, trivial, trivial, trivial⟩

theorem a21475 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0536.g21475 ⟨trivial, a21474, trivial⟩

theorem a21476 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0536.g21476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21477 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0536.g21477 ⟨a21476, a21475, trivial, trivial, trivial, a21473, trivial⟩

theorem a21478 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0536.g21478 ⟨a21477, a21472, trivial⟩

theorem a21479 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0536.g21479 ⟨trivial, trivial, trivial, trivial⟩

theorem a21480 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0537.g21480 ⟨trivial, a21479, trivial⟩

theorem a21481 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0537.g21481 ⟨trivial, a21480, trivial, trivial, trivial⟩

theorem a21482 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0537.g21482 ⟨trivial, trivial, trivial, trivial⟩

theorem a21483 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0537.g21483 ⟨trivial, a21482, trivial⟩

theorem a21484 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0537.g21484 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21485 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0537.g21485 ⟨a21484, a21483, trivial, a21481, trivial⟩

theorem a21486 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0537.g21486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21487 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0537.g21487 ⟨a21486, trivial, trivial⟩

theorem a21488 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0537.g21488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21489 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0537.g21489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21490 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0537.g21490 ⟨a21489, a21488, trivial⟩

theorem a21491 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0537.g21491 ⟨trivial, a21490, trivial⟩

theorem a21492 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0537.g21492 ⟨trivial, a21491, trivial, a21487, trivial⟩

theorem a21493 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0537.g21493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21494 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0537.g21494 ⟨trivial, trivial, a21493, trivial⟩

theorem a21495 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0537.g21495 ⟨trivial, trivial, trivial, trivial⟩

theorem a21496 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0537.g21496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21497 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0537.g21497 ⟨trivial, trivial, a21496, trivial⟩

theorem a21498 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0537.g21498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21499 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0537.g21499 ⟨trivial, a21498, trivial⟩

theorem a21500 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0537.g21500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21501 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0537.g21501 ⟨a21500, a21499, trivial, trivial, trivial, a21497, trivial⟩

theorem a21502 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0537.g21502 ⟨a21501, a21495, a21494, trivial⟩

theorem a21503 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0537.g21503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21504 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0537.g21504 ⟨trivial, trivial, a21503, trivial⟩

theorem a21505 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0537.g21505 ⟨trivial, a21504, trivial⟩

theorem a21506 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0537.g21506 ⟨trivial, a21505, trivial, trivial, trivial⟩

theorem a21507 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0537.g21507 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21508 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0537.g21508 ⟨trivial, a21507, trivial⟩

theorem a21509 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0537.g21509 ⟨trivial, a21508, trivial, trivial, trivial⟩

theorem a21510 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0537.g21510 ⟨trivial, a21509, trivial⟩

theorem a21511 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0537.g21511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21512 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0537.g21512 ⟨a21511, a21510, trivial, trivial, trivial, a21506, trivial⟩

theorem a21513 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0537.g21513 ⟨a21512, a21502, trivial⟩

theorem a21514 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0537.g21514 ⟨trivial, a21513, trivial⟩

theorem a21515 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0537.g21515 ⟨trivial, trivial, trivial, trivial⟩

theorem a21516 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0537.g21516 ⟨trivial, trivial, a21515, trivial⟩

theorem a21517 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0537.g21517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21518 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0537.g21518 ⟨a21517, trivial, a21516, trivial⟩

theorem a21519 : GoodAt (mkPar 10 4) tab10 [0, 2, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0537.g21519 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21520 : GoodAt (mkPar 10 4) tab10 [2, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0538.g21520 ⟨trivial, trivial, trivial, a21519, trivial⟩

theorem a21521 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0538.g21521 ⟨trivial, trivial, trivial, trivial⟩

theorem a21522 : GoodAt (mkPar 10 4) tab10 [2, 3, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0538.g21522 ⟨trivial, a21521, trivial⟩

theorem a21523 : GoodAt (mkPar 10 4) tab10 [3, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0538.g21523 ⟨trivial, a21522, trivial, trivial, trivial⟩

theorem a21524 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0538.g21524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21525 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0538.g21525 ⟨trivial, a21524, trivial⟩

theorem a21526 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0538.g21526 ⟨trivial, a21525, trivial, trivial, trivial⟩

theorem a21527 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0538.g21527 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21528 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0538.g21528 ⟨trivial, a21527, trivial⟩

theorem a21529 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0538.g21529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21530 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0538.g21530 ⟨a21529, a21528, a21526, trivial⟩

theorem a21531 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0538.g21531 ⟨trivial, a21530, trivial⟩

theorem a21532 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0538.g21532 ⟨trivial, trivial, trivial, trivial⟩

theorem a21533 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0538.g21533 ⟨a21532, trivial⟩

theorem a21534 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block0538.g21534 ⟨a21533, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21535 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 18 Block0538.g21535 ⟨a21534, a21531, trivial, a21523, a21520, trivial, a21518, trivial⟩

theorem a21536 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0538.g21536 ⟨a21535, a21514, a21492, a21485, trivial, a21478, trivial⟩

theorem a21537 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0538.g21537 ⟨a21536, trivial, trivial⟩

theorem a21538 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0538.g21538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21539 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0538.g21539 ⟨a21538, trivial, trivial⟩

theorem a21540 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0538.g21540 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21541 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0538.g21541 ⟨a21540, trivial⟩

theorem a21542 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0538.g21542 ⟨trivial, trivial, trivial, trivial, a21541, trivial⟩

theorem a21543 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0538.g21543 ⟨a21542, a21539, trivial, trivial⟩

theorem a21544 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0538.g21544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21545 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0538.g21545 ⟨trivial, trivial, trivial, trivial, a21544, trivial⟩

theorem a21546 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0538.g21546 ⟨a21545, trivial, a21543, trivial⟩

theorem a21547 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0538.g21547 ⟨trivial, trivial, trivial, trivial⟩

theorem a21548 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0538.g21548 ⟨trivial, a21547, trivial⟩

theorem a21549 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0538.g21549 ⟨trivial, a21548, trivial, trivial⟩

theorem a21550 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0538.g21550 ⟨trivial, trivial, a21549, trivial⟩

theorem a21551 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0538.g21551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21552 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0538.g21552 ⟨trivial, a21551, trivial⟩

theorem a21553 : GoodAt (mkPar 10 4) tab10 [1, 4, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0538.g21553 ⟨trivial, a21552, trivial⟩

theorem a21554 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0538.g21554 ⟨trivial, a21553, trivial, trivial⟩

theorem a21555 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0538.g21555 ⟨trivial, trivial, trivial, trivial⟩

theorem a21556 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0538.g21556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21557 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0538.g21557 ⟨trivial, trivial, a21556, trivial⟩

theorem a21558 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0538.g21558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21559 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0538.g21559 ⟨trivial, a21558, trivial⟩

theorem a21560 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0539.g21560 ⟨trivial, a21559, trivial, trivial, trivial, a21557, trivial⟩

theorem a21561 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0539.g21561 ⟨a21560, a21555, trivial, trivial⟩

theorem a21562 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0539.g21562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21563 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0539.g21563 ⟨trivial, trivial, trivial, trivial, trivial, a21562, trivial⟩

theorem a21564 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0539.g21564 ⟨a21563, a21561, trivial⟩

theorem a21565 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0539.g21565 ⟨trivial, a21564, trivial⟩

theorem a21566 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0539.g21566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21567 : GoodAt (mkPar 10 4) tab10 [0, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0539.g21567 ⟨trivial, trivial, trivial, a21566, trivial⟩

theorem a21568 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0539.g21568 ⟨trivial, trivial, trivial, trivial⟩

theorem a21569 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0539.g21569 ⟨trivial, a21568, trivial⟩

theorem a21570 : GoodAt (mkPar 10 4) tab10 [4, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0539.g21570 ⟨trivial, a21569, trivial, trivial⟩

theorem a21571 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0539.g21571 ⟨trivial, trivial, trivial, trivial⟩

theorem a21572 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0539.g21572 ⟨trivial, a21571, trivial⟩

theorem a21573 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0539.g21573 ⟨trivial, a21572, trivial, trivial, trivial⟩

theorem a21574 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0539.g21574 ⟨trivial, trivial, a21573, trivial⟩

theorem a21575 : GoodAt (mkPar 10 4) tab10 [6, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0539.g21575 ⟨trivial, a21574, trivial⟩

theorem a21576 : GoodAt (mkPar 10 4) tab10 [7, 6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0539.g21576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21577 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0539.g21577 ⟨a21576, a21575, trivial, a21570, trivial, trivial, trivial, a21567, trivial⟩

theorem a21578 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0539.g21578 ⟨a21577, a21565, a21554, a21550, trivial, trivial, a21546, trivial⟩

theorem a21579 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0539.g21579 ⟨a21578, trivial, trivial⟩

theorem a21580 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0539.g21580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21581 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0539.g21581 ⟨a21580, trivial, trivial⟩

theorem a21582 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0539.g21582 ⟨trivial, a21581, trivial⟩

theorem a21583 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0539.g21583 ⟨a21582, a21579, trivial⟩

theorem a21584 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0539.g21584 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21585 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0539.g21585 ⟨a21584, trivial, trivial, trivial⟩

theorem a21586 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0539.g21586 ⟨trivial, trivial, a21585, trivial⟩

theorem a21587 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0539.g21587 ⟨trivial, trivial, trivial⟩

theorem a21588 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0539.g21588 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21589 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0539.g21589 ⟨a21588, a21587, a21586, trivial⟩

theorem a21590 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0539.g21590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21591 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0539.g21591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21592 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block0539.g21592 ⟨a21591, trivial, trivial, trivial, trivial, a21590, trivial⟩

theorem a21593 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0539.g21593 ⟨a21592, a21589, trivial⟩

theorem a21594 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0539.g21594 ⟨trivial, a21593, trivial⟩

theorem a21595 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0539.g21595 ⟨trivial, trivial, trivial, trivial⟩

theorem a21596 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0539.g21596 ⟨trivial, trivial, a21595, trivial⟩

theorem a21597 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0539.g21597 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21598 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0539.g21598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21599 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0539.g21599 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
