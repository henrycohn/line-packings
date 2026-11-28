module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1712
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1713
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1714
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1715
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0427

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a68480 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1712.g68480 ⟨trivial, trivial, trivial, trivial⟩

theorem a68481 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1712.g68481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68482 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68482 ⟨trivial, a68481, trivial⟩

theorem a68483 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1712.g68483 ⟨trivial, a68482, trivial, trivial, trivial, trivial, a68480, trivial⟩

theorem a68484 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1712.g68484 ⟨a68483, a68479, trivial, trivial⟩

theorem a68485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1712.g68485 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68486 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1712.g68486 ⟨trivial, trivial, trivial, trivial, a68485, trivial⟩

theorem a68487 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1712.g68487 ⟨a68486, a68484, trivial⟩

theorem a68488 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68488 ⟨trivial, a68487, trivial⟩

theorem a68489 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1712.g68489 ⟨trivial, trivial, trivial, trivial⟩

theorem a68490 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68490 ⟨trivial, a68489, trivial⟩

theorem a68491 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1712.g68491 ⟨trivial, a68490, trivial, trivial⟩

theorem a68492 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1712.g68492 ⟨trivial, trivial, trivial, a68491, trivial⟩

theorem a68493 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1712.g68493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68494 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1712.g68494 ⟨a68493, trivial⟩

theorem a68495 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1712.g68495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68496 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1712.g68496 ⟨a68495, trivial⟩

theorem a68497 : GoodAt (mkPar 12 5) tab12 [3, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1712.g68497 ⟨trivial, a68496, trivial, a68494, trivial⟩

theorem a68498 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1712.g68498 ⟨trivial, trivial, trivial, trivial⟩

theorem a68499 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68499 ⟨trivial, a68498, trivial⟩

theorem a68500 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1712.g68500 ⟨trivial, a68499, trivial, trivial, trivial⟩

theorem a68501 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1712.g68501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68502 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68502 ⟨trivial, a68501, trivial⟩

theorem a68503 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1712.g68503 ⟨trivial, a68502, a68500, trivial⟩

theorem a68504 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1712.g68504 ⟨a68503, trivial⟩

theorem a68505 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1712.g68505 ⟨trivial, a68504, trivial, trivial, trivial⟩

theorem a68506 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1712.g68506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68507 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1712.g68507 ⟨trivial, trivial, a68506, trivial⟩

theorem a68508 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68508 ⟨trivial, a68507, trivial⟩

theorem a68509 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1712.g68509 ⟨trivial, a68508, trivial, trivial, trivial⟩

theorem a68510 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1712.g68510 ⟨trivial, trivial, trivial, trivial⟩

theorem a68511 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68511 ⟨trivial, a68510, trivial⟩

theorem a68512 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1712.g68512 ⟨trivial, a68511, trivial, trivial, trivial⟩

theorem a68513 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68513 ⟨trivial, a68512, trivial⟩

theorem a68514 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1712.g68514 ⟨trivial, a68513, a68509, trivial⟩

theorem a68515 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1712.g68515 ⟨trivial, a68514, trivial⟩

theorem a68516 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1712.g68516 ⟨trivial, trivial, trivial, trivial⟩

theorem a68517 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1712.g68517 ⟨a68516, trivial⟩

theorem a68518 : GoodAt (mkPar 12 5) tab12 [7, 5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1712.g68518 ⟨a68517, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68519 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block1712.g68519 ⟨a68518, a68515, trivial, a68505, a68497, trivial, trivial, a68492, trivial⟩

theorem a68520 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1713.g68520 ⟨a68519, a68488, a68470, trivial, trivial, a68462, trivial⟩

theorem a68521 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1713.g68521 ⟨a68520, trivial, trivial, a68458, trivial⟩

theorem a68522 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1713.g68522 ⟨a68521, a68441, trivial⟩

theorem a68523 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1713.g68523 ⟨trivial, trivial, trivial, trivial⟩

theorem a68524 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1713.g68524 ⟨trivial, trivial, a68523, trivial⟩

theorem a68525 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1713.g68525 ⟨a68524, trivial⟩

theorem a68526 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1713.g68526 ⟨trivial, a68525, trivial, trivial, trivial⟩

theorem a68527 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1713.g68527 ⟨trivial, trivial, trivial, trivial⟩

theorem a68528 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1713.g68528 ⟨a68527, trivial⟩

theorem a68529 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1713.g68529 ⟨trivial, a68528, trivial, trivial, trivial, trivial⟩

theorem a68530 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1713.g68530 ⟨a68529, trivial, a68526, trivial⟩

theorem a68531 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1713.g68531 ⟨trivial, trivial, trivial⟩

theorem a68532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1713.g68532 ⟨trivial, a68531, trivial, trivial, trivial, trivial⟩

theorem a68533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1713.g68533 ⟨trivial, trivial, a68532, trivial⟩

theorem a68534 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1713.g68534 ⟨trivial, trivial, trivial, a68533, trivial⟩

theorem a68535 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1713.g68535 ⟨trivial, trivial, a68534, trivial⟩

theorem a68536 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1713.g68536 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68537 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1713.g68537 ⟨trivial, trivial, a68536, trivial⟩

theorem a68538 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1713.g68538 ⟨a68537, trivial⟩

theorem a68539 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1713.g68539 ⟨trivial, a68538, trivial, trivial⟩

theorem a68540 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1713.g68540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68541 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1713.g68541 ⟨trivial, trivial, a68540, trivial⟩

theorem a68542 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1713.g68542 ⟨trivial, trivial, trivial, a68541, trivial⟩

theorem a68543 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1713.g68543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68544 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1713.g68544 ⟨a68543, trivial, a68542, trivial⟩

theorem a68545 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1713.g68545 ⟨trivial, a68544, trivial⟩

theorem a68546 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1713.g68546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68547 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1713.g68547 ⟨trivial, trivial, a68546, trivial⟩

theorem a68548 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1713.g68548 ⟨a68547, trivial⟩

theorem a68549 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1713.g68549 ⟨a68548, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68550 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1713.g68550 ⟨a68549, a68545, a68539, trivial, trivial, trivial, a68535, trivial⟩

theorem a68551 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1713.g68551 ⟨a68550, a68530, trivial, trivial⟩

theorem a68552 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1713.g68552 ⟨a68551, trivial, trivial⟩

theorem a68553 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1713.g68553 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68554 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1713.g68554 ⟨a68553, trivial, trivial⟩

theorem a68555 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1713.g68555 ⟨trivial, trivial, trivial⟩

theorem a68556 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1713.g68556 ⟨trivial, a68555, trivial⟩

theorem a68557 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1713.g68557 ⟨trivial, trivial, trivial, trivial⟩

theorem a68558 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1713.g68558 ⟨trivial, a68557, trivial⟩

theorem a68559 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1713.g68559 ⟨trivial, a68558, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68560 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1714.g68560 ⟨a68559, a68556, trivial, trivial, a68554, trivial⟩

theorem a68561 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1714.g68561 ⟨a68560, a68552, trivial⟩

theorem a68562 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1714.g68562 ⟨trivial, trivial, trivial, trivial⟩

theorem a68563 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1714.g68563 ⟨trivial, trivial, trivial, trivial⟩

theorem a68564 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1714.g68564 ⟨trivial, a68563, trivial⟩

theorem a68565 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1714.g68565 ⟨trivial, a68564, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68566 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1714.g68566 ⟨a68565, trivial, trivial, trivial, a68562, trivial⟩

theorem a68567 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1714.g68567 ⟨a68566, trivial, trivial⟩

theorem a68568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1714.g68568 ⟨trivial, trivial, trivial, trivial⟩

theorem a68569 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1714.g68569 ⟨trivial, trivial, trivial, trivial, a68568, trivial⟩

theorem a68570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1714.g68570 ⟨a68569, a68567, trivial⟩

theorem a68571 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1714.g68571 ⟨trivial, a68570, trivial⟩

theorem a68572 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1714.g68572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68573 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1714.g68573 ⟨a68572, trivial, trivial⟩

theorem a68574 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1714.g68574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68575 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1714.g68575 ⟨a68574, trivial, a68573, trivial⟩

theorem a68576 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1714.g68576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68577 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1714.g68577 ⟨a68576, trivial, trivial⟩

theorem a68578 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1714.g68578 ⟨trivial, trivial, a68577, trivial⟩

theorem a68579 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1714.g68579 ⟨trivial, a68578, trivial⟩

theorem a68580 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1714.g68580 ⟨trivial, trivial, trivial, trivial⟩

theorem a68581 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1714.g68581 ⟨trivial, a68580, trivial⟩

theorem a68582 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1714.g68582 ⟨trivial, a68581, trivial, trivial⟩

theorem a68583 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1714.g68583 ⟨trivial, trivial, trivial, a68582, trivial⟩

theorem a68584 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1714.g68584 ⟨trivial, trivial, trivial, trivial⟩

theorem a68585 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1714.g68585 ⟨trivial, a68584, trivial⟩

theorem a68586 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1714.g68586 ⟨trivial, a68585, trivial, trivial⟩

theorem a68587 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1714.g68587 ⟨trivial, trivial, trivial, a68586, trivial⟩

theorem a68588 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1714.g68588 ⟨trivial, a68587, trivial⟩

theorem a68589 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1714.g68589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68590 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1714.g68590 ⟨a68589, a68588, trivial, trivial, trivial, trivial, trivial, trivial, a68583, trivial⟩

theorem a68591 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1714.g68591 ⟨a68590, a68579, trivial, trivial, trivial, a68575, trivial⟩

theorem a68592 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1714.g68592 ⟨a68591, a68571, a68561, trivial⟩

theorem a68593 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1714.g68593 ⟨trivial, trivial, trivial⟩

theorem a68594 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1714.g68594 ⟨trivial, a68593, trivial⟩

theorem a68595 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1714.g68595 ⟨trivial, a68594, trivial, trivial, trivial⟩

theorem a68596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1714.g68596 ⟨a68595, trivial, trivial⟩

theorem a68597 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1714.g68597 ⟨trivial, a68596, trivial⟩

theorem a68598 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1714.g68598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68599 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1714.g68599 ⟨a68598, a68597, trivial⟩

theorem a68600 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1715.g68600 ⟨trivial, trivial, trivial, trivial⟩

theorem a68601 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1715.g68601 ⟨a68600, trivial, trivial⟩

theorem a68602 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1715.g68602 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68603 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1715.g68603 ⟨a68602, trivial, trivial⟩

theorem a68604 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1715.g68604 ⟨trivial, a68603, trivial⟩

theorem a68605 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1715.g68605 ⟨trivial, trivial, trivial, trivial⟩

theorem a68606 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1715.g68606 ⟨trivial, a68605, trivial⟩

theorem a68607 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1715.g68607 ⟨trivial, a68606, trivial, trivial, trivial, trivial, trivial⟩

theorem a68608 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1715.g68608 ⟨a68607, a68604, trivial, trivial, trivial⟩

theorem a68609 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1715.g68609 ⟨a68608, trivial, trivial⟩

theorem a68610 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1715.g68610 ⟨trivial, a68609, trivial⟩

theorem a68611 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1715.g68611 ⟨trivial, trivial, trivial, trivial⟩

theorem a68612 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1715.g68612 ⟨trivial, trivial, trivial, trivial⟩

theorem a68613 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1715.g68613 ⟨trivial, a68612, trivial⟩

theorem a68614 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1715.g68614 ⟨trivial, a68613, trivial⟩

theorem a68615 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1715.g68615 ⟨trivial, a68614, trivial, trivial, a68611, trivial⟩

theorem a68616 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1715.g68616 ⟨a68615, a68610, trivial⟩

theorem a68617 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1715.g68617 ⟨trivial, a68616, trivial⟩

theorem a68618 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1715.g68618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68619 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1715.g68619 ⟨a68618, a68617, a68601, a68599, trivial⟩

theorem a68620 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1715.g68620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68621 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1715.g68621 ⟨a68620, trivial⟩

theorem a68622 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1715.g68622 ⟨trivial, a68621, trivial, trivial⟩

theorem a68623 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1715.g68623 ⟨trivial, trivial, a68622, trivial⟩

theorem a68624 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1715.g68624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68625 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1715.g68625 ⟨trivial, a68624, trivial⟩

theorem a68626 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1715.g68626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68627 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1715.g68627 ⟨a68626, a68625, trivial, trivial, trivial, trivial⟩

theorem a68628 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1715.g68628 ⟨trivial, trivial, a68627, trivial⟩

theorem a68629 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1715.g68629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68630 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1715.g68630 ⟨a68629, trivial, trivial, a68628, trivial⟩

theorem a68631 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1715.g68631 ⟨trivial, trivial, trivial, trivial⟩

theorem a68632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1715.g68632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68633 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1715.g68633 ⟨trivial, trivial, a68632, trivial⟩

theorem a68634 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1715.g68634 ⟨trivial, trivial, trivial, trivial, a68633, trivial⟩

theorem a68635 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1715.g68635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68636 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1715.g68636 ⟨trivial, trivial, trivial, a68635, trivial⟩

theorem a68637 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1715.g68637 ⟨trivial, a68636, trivial⟩

theorem a68638 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1715.g68638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68639 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1715.g68639 ⟨a68638, a68637, trivial, trivial, trivial, trivial, a68634, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
