module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1512
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1513
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1514
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1515
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0377

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a60480 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1512.g60480 ⟨trivial, trivial, trivial⟩

theorem a60481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1512.g60481 ⟨trivial, a60480, trivial, trivial, trivial⟩

theorem a60482 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1512.g60482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60483 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1512.g60483 ⟨trivial, a60482, trivial⟩

theorem a60484 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1512.g60484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60485 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1512.g60485 ⟨a60484, a60483, trivial, trivial, a60481, trivial⟩

theorem a60486 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1512.g60486 ⟨a60485, a60479, trivial⟩

theorem a60487 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1512.g60487 ⟨trivial, trivial, trivial⟩

theorem a60488 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1512.g60488 ⟨a60487, a60486, trivial⟩

theorem a60489 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1512.g60489 ⟨trivial, trivial, trivial⟩

theorem a60490 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1512.g60490 ⟨trivial, trivial, trivial⟩

theorem a60491 : GoodAt (mkPar 12 5) tab12 [2, 2, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1512.g60491 ⟨trivial, a60490, trivial⟩

theorem a60492 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1512.g60492 ⟨trivial, a60491, trivial, a60489, trivial⟩

theorem a60493 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1512.g60493 ⟨a60492, a60488, a60462, trivial⟩

theorem a60494 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1512.g60494 ⟨trivial, trivial, trivial⟩

theorem a60495 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1512.g60495 ⟨trivial, trivial, trivial⟩

theorem a60496 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1512.g60496 ⟨a60495, trivial⟩

theorem a60497 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1512.g60497 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60498 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1512.g60498 ⟨trivial, a60497, trivial⟩

theorem a60499 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1512.g60499 ⟨a60498, trivial⟩

theorem a60500 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1512.g60500 ⟨a60499, a60496, trivial, trivial, trivial⟩

theorem a60501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1512.g60501 ⟨a60500, a60494, trivial, trivial⟩

theorem a60502 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1512.g60502 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60503 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1512.g60503 ⟨a60502, trivial⟩

theorem a60504 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1512.g60504 ⟨trivial, a60503, trivial⟩

theorem a60505 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1512.g60505 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60506 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1512.g60506 ⟨a60505, a60504, trivial, trivial, trivial⟩

theorem a60507 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1512.g60507 ⟨a60506, a60501, trivial⟩

theorem a60508 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1512.g60508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60509 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1512.g60509 ⟨a60508, trivial⟩

theorem a60510 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1512.g60510 ⟨trivial, a60509, trivial⟩

theorem a60511 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1512.g60511 ⟨trivial, a60510, trivial, trivial, trivial, trivial, trivial⟩

theorem a60512 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1512.g60512 ⟨a60511, trivial, trivial, trivial⟩

theorem a60513 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1512.g60513 ⟨a60512, a60507, trivial⟩

theorem a60514 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1512.g60514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60515 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1512.g60515 ⟨trivial, a60514, trivial⟩

theorem a60516 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1512.g60516 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60517 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1512.g60517 ⟨a60516, a60515, trivial⟩

theorem a60518 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1512.g60518 ⟨trivial, trivial, trivial, trivial⟩

theorem a60519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1512.g60519 ⟨trivial, trivial, trivial⟩

theorem a60520 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1513.g60520 ⟨trivial, a60519, trivial, trivial⟩

theorem a60521 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60521 ⟨trivial, a60520, trivial⟩

theorem a60522 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60522 ⟨trivial, a60521, trivial⟩

theorem a60523 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1513.g60523 ⟨trivial, trivial, trivial⟩

theorem a60524 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60524 ⟨trivial, a60523, trivial⟩

theorem a60525 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1513.g60525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60526 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1513.g60526 ⟨a60525, a60524, a60522, trivial, trivial, trivial, a60518, trivial⟩

theorem a60527 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1513.g60527 ⟨a60526, trivial, trivial, a60517, trivial⟩

theorem a60528 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1513.g60528 ⟨a60527, a60513, trivial⟩

theorem a60529 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1513.g60529 ⟨trivial, trivial, trivial⟩

theorem a60530 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1513.g60530 ⟨trivial, trivial, trivial⟩

theorem a60531 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60531 ⟨trivial, a60530, trivial⟩

theorem a60532 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1513.g60532 ⟨trivial, a60531, a60529, trivial⟩

theorem a60533 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1513.g60533 ⟨trivial, trivial, trivial⟩

theorem a60534 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60534 ⟨trivial, a60533, trivial⟩

theorem a60535 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1513.g60535 ⟨trivial, trivial, trivial, trivial⟩

theorem a60536 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60536 ⟨trivial, a60535, trivial⟩

theorem a60537 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1513.g60537 ⟨trivial, a60536, trivial, trivial, trivial⟩

theorem a60538 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1513.g60538 ⟨trivial, trivial, trivial, trivial⟩

theorem a60539 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60539 ⟨trivial, a60538, trivial⟩

theorem a60540 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60540 ⟨trivial, a60539, trivial⟩

theorem a60541 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1513.g60541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60542 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 46 Block1513.g60542 ⟨a60541, trivial, a60540, trivial, trivial, trivial, a60537, trivial⟩

theorem a60543 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1513.g60543 ⟨a60542, a60534, trivial, trivial, a60532, trivial⟩

theorem a60544 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1513.g60544 ⟨a60543, a60528, trivial⟩

theorem a60545 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1513.g60545 ⟨trivial, trivial, trivial⟩

theorem a60546 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60546 ⟨trivial, a60545, trivial⟩

theorem a60547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1513.g60547 ⟨a60546, a60544, trivial⟩

theorem a60548 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1513.g60548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60549 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1513.g60549 ⟨a60548, trivial⟩

theorem a60550 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1513.g60550 ⟨trivial, a60549, trivial, trivial, trivial, trivial⟩

theorem a60551 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1513.g60551 ⟨a60550, trivial, trivial, trivial⟩

theorem a60552 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60552 ⟨trivial, a60551, trivial⟩

theorem a60553 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1513.g60553 ⟨trivial, a60552, trivial⟩

theorem a60554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1513.g60554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60555 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1513.g60555 ⟨a60554, a60553, trivial⟩

theorem a60556 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1513.g60556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1513.g60557 ⟨a60556, a60555, trivial⟩

theorem a60558 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1513.g60558 ⟨trivial, trivial, trivial, trivial⟩

theorem a60559 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1513.g60559 ⟨trivial, trivial, trivial, trivial⟩

theorem a60560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60560 ⟨trivial, a60559, trivial⟩

theorem a60561 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60561 ⟨trivial, a60560, trivial⟩

theorem a60562 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1514.g60562 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60563 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1514.g60563 ⟨a60562, a60561, trivial⟩

theorem a60564 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1514.g60564 ⟨trivial, trivial, trivial⟩

theorem a60565 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60565 ⟨trivial, a60564, trivial⟩

theorem a60566 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1514.g60566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60567 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1514.g60567 ⟨a60566, a60565, a60563, trivial⟩

theorem a60568 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60568 ⟨trivial, a60567, trivial⟩

theorem a60569 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1514.g60569 ⟨trivial, trivial, trivial, trivial⟩

theorem a60570 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1514.g60570 ⟨trivial, trivial, trivial, trivial⟩

theorem a60571 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1514.g60571 ⟨trivial, trivial, trivial, a60570, trivial⟩

theorem a60572 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60572 ⟨trivial, a60571, trivial⟩

theorem a60573 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1514.g60573 ⟨trivial, a60572, trivial, trivial, trivial, trivial, trivial, a60569, trivial⟩

theorem a60574 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1514.g60574 ⟨a60573, a60568, a60558, trivial, trivial, a60557, trivial⟩

theorem a60575 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1514.g60575 ⟨a60574, a60547, trivial, trivial⟩

theorem a60576 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1514.g60576 ⟨trivial, trivial, trivial, trivial⟩

theorem a60577 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1514.g60577 ⟨trivial, trivial, trivial⟩

theorem a60578 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1514.g60578 ⟨trivial, a60577, trivial, trivial, trivial, trivial, trivial⟩

theorem a60579 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1514.g60579 ⟨a60578, trivial, trivial, trivial⟩

theorem a60580 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1514.g60580 ⟨a60579, trivial, trivial⟩

theorem a60581 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1514.g60581 ⟨trivial, trivial, trivial⟩

theorem a60582 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1514.g60582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60583 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1514.g60583 ⟨a60582, trivial, trivial, a60581, trivial⟩

theorem a60584 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1514.g60584 ⟨a60583, a60580, trivial⟩

theorem a60585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1514.g60585 ⟨trivial, trivial, trivial, trivial⟩

theorem a60586 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1514.g60586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60587 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1514.g60587 ⟨a60586, trivial, trivial, trivial, a60585, trivial⟩

theorem a60588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1514.g60588 ⟨a60587, a60584, trivial⟩

theorem a60589 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60589 ⟨trivial, a60588, trivial⟩

theorem a60590 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1514.g60590 ⟨trivial, trivial, trivial, trivial⟩

theorem a60591 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1514.g60591 ⟨trivial, trivial, trivial⟩

theorem a60592 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60592 ⟨trivial, a60591, trivial⟩

theorem a60593 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60593 ⟨trivial, a60592, trivial⟩

theorem a60594 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1514.g60594 ⟨trivial, a60593, trivial, trivial⟩

theorem a60595 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1514.g60595 ⟨trivial, trivial, trivial⟩

theorem a60596 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1514.g60596 ⟨trivial, trivial, a60595, trivial⟩

theorem a60597 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1514.g60597 ⟨trivial, a60596, trivial⟩

theorem a60598 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1514.g60598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60599 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1514.g60599 ⟨a60598, a60597, a60594, trivial, trivial, a60590, trivial⟩

theorem a60600 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1515.g60600 ⟨a60599, a60589, trivial, trivial⟩

theorem a60601 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60601 ⟨trivial, a60600, trivial⟩

theorem a60602 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1515.g60602 ⟨trivial, trivial, trivial⟩

theorem a60603 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60603 ⟨trivial, a60602, trivial⟩

theorem a60604 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1515.g60604 ⟨trivial, a60603, trivial, trivial, trivial⟩

theorem a60605 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1515.g60605 ⟨trivial, trivial, trivial⟩

theorem a60606 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60606 ⟨trivial, a60605, trivial⟩

theorem a60607 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60607 ⟨trivial, a60606, trivial⟩

theorem a60608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60608 ⟨trivial, a60607, trivial⟩

theorem a60609 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60609 ⟨trivial, a60608, trivial⟩

theorem a60610 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1515.g60610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60611 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1515.g60611 ⟨a60610, a60609, a60604, trivial, trivial⟩

theorem a60612 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1515.g60612 ⟨trivial, trivial, trivial⟩

theorem a60613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1515.g60613 ⟨trivial, trivial, a60612, trivial⟩

theorem a60614 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60614 ⟨trivial, a60613, trivial⟩

theorem a60615 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1515.g60615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60616 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60616 ⟨trivial, a60615, trivial⟩

theorem a60617 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1515.g60617 ⟨trivial, a60616, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60618 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1515.g60618 ⟨a60617, a60614, trivial, trivial, trivial⟩

theorem a60619 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60619 ⟨trivial, a60618, trivial⟩

theorem a60620 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1515.g60620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60621 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1515.g60621 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60622 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60622 ⟨trivial, a60621, trivial⟩

theorem a60623 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 382 Block1515.g60623 ⟨trivial, a60622, trivial, trivial, trivial, trivial, trivial, trivial, a60620, trivial⟩

theorem a60624 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1515.g60624 ⟨a60623, a60619, trivial, trivial, trivial, trivial, a60611, trivial⟩

theorem a60625 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1515.g60625 ⟨a60624, a60601, a60576, a60575, trivial⟩

theorem a60626 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1515.g60626 ⟨trivial, trivial, trivial⟩

theorem a60627 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60627 ⟨trivial, a60626, trivial⟩

theorem a60628 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1515.g60628 ⟨trivial, a60627, trivial, trivial⟩

theorem a60629 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1515.g60629 ⟨trivial, trivial, trivial, a60628, trivial⟩

theorem a60630 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60630 ⟨trivial, a60629, trivial⟩

theorem a60631 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1515.g60631 ⟨a60630, a60625, trivial⟩

theorem a60632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1515.g60632 ⟨trivial, trivial, trivial⟩

theorem a60633 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60633 ⟨trivial, a60632, trivial⟩

theorem a60634 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60634 ⟨trivial, a60633, trivial⟩

theorem a60635 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60635 ⟨trivial, a60634, trivial⟩

theorem a60636 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1515.g60636 ⟨trivial, trivial, a60635, trivial⟩

theorem a60637 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1515.g60637 ⟨trivial, trivial, trivial, trivial⟩

theorem a60638 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1515.g60638 ⟨a60637, trivial⟩

theorem a60639 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1515.g60639 ⟨trivial, a60638, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
