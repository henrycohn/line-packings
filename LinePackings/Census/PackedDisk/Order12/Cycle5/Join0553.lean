module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2212
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2213
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2214
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2215
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0552

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a88480 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88480 ⟨trivial, a88479, trivial⟩

theorem a88481 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2212.g88481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2212.g88482 ⟨a88481, a88480, a88478, trivial⟩

theorem a88483 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2212.g88483 ⟨trivial, trivial, trivial, trivial⟩

theorem a88484 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2212.g88484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88485 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2212.g88485 ⟨a88484, a88483, trivial⟩

theorem a88486 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2212.g88486 ⟨trivial, trivial, trivial, trivial⟩

theorem a88487 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88487 ⟨trivial, a88486, trivial⟩

theorem a88488 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2212.g88488 ⟨trivial, a88487, trivial, trivial, trivial, trivial⟩

theorem a88489 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2212.g88489 ⟨a88488, a88485, trivial⟩

theorem a88490 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88490 ⟨trivial, a88489, trivial⟩

theorem a88491 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2212.g88491 ⟨trivial, trivial, trivial, trivial⟩

theorem a88492 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88492 ⟨trivial, a88491, trivial⟩

theorem a88493 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2212.g88493 ⟨trivial, a88492, trivial, trivial, trivial⟩

theorem a88494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2212.g88494 ⟨trivial, trivial, trivial, trivial⟩

theorem a88495 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88495 ⟨trivial, a88494, trivial⟩

theorem a88496 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2212.g88496 ⟨trivial, a88495, trivial, trivial⟩

theorem a88497 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88497 ⟨trivial, a88496, trivial⟩

theorem a88498 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2212.g88498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88499 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2212.g88499 ⟨a88498, a88497, trivial, trivial, trivial, trivial, trivial, a88493, trivial⟩

theorem a88500 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2212.g88500 ⟨a88499, a88490, trivial, trivial, a88482, trivial⟩

theorem a88501 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2212.g88501 ⟨a88500, a88475, trivial⟩

theorem a88502 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2212.g88502 ⟨trivial, trivial, trivial⟩

theorem a88503 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88503 ⟨trivial, a88502, trivial⟩

theorem a88504 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2212.g88504 ⟨a88503, a88501, trivial⟩

theorem a88505 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2212.g88505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88506 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88506 ⟨trivial, a88505, trivial⟩

theorem a88507 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2212.g88507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2212.g88508 ⟨a88507, trivial, trivial, trivial⟩

theorem a88509 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2212.g88509 ⟨a88508, a88506, trivial⟩

theorem a88510 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88510 ⟨trivial, a88509, trivial⟩

theorem a88511 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2212.g88511 ⟨trivial, trivial, trivial⟩

theorem a88512 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2212.g88512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88513 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2212.g88513 ⟨a88512, trivial, trivial, trivial, a88511, trivial⟩

theorem a88514 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2212.g88514 ⟨a88513, a88510, trivial⟩

theorem a88515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2212.g88515 ⟨trivial, trivial, trivial, trivial⟩

theorem a88516 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2212.g88516 ⟨trivial, a88515, trivial⟩

theorem a88517 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2212.g88517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88518 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2212.g88518 ⟨a88517, trivial, trivial, trivial, trivial⟩

theorem a88519 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2212.g88519 ⟨a88518, a88516, trivial, trivial⟩

theorem a88520 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88520 ⟨trivial, a88519, trivial⟩

theorem a88521 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2213.g88521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88522 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2213.g88522 ⟨a88521, trivial, trivial, trivial, trivial, trivial⟩

theorem a88523 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2213.g88523 ⟨a88522, a88520, trivial⟩

theorem a88524 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88524 ⟨trivial, a88523, trivial⟩

theorem a88525 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2213.g88525 ⟨trivial, trivial, trivial, trivial⟩

theorem a88526 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2213.g88526 ⟨trivial, trivial, trivial, trivial⟩

theorem a88527 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88527 ⟨trivial, a88526, trivial⟩

theorem a88528 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2213.g88528 ⟨trivial, a88527, trivial, trivial, trivial, a88525, trivial⟩

theorem a88529 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2213.g88529 ⟨a88528, a88524, a88514, trivial⟩

theorem a88530 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2213.g88530 ⟨trivial, trivial, trivial, trivial⟩

theorem a88531 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88531 ⟨trivial, a88530, trivial⟩

theorem a88532 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2213.g88532 ⟨trivial, trivial, a88531, trivial⟩

theorem a88533 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2213.g88533 ⟨trivial, trivial, trivial, trivial⟩

theorem a88534 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88534 ⟨trivial, a88533, trivial⟩

theorem a88535 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88535 ⟨trivial, a88534, trivial⟩

theorem a88536 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2213.g88536 ⟨trivial, a88535, a88532, trivial, trivial⟩

theorem a88537 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2213.g88537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88538 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2213.g88538 ⟨a88537, trivial, trivial⟩

theorem a88539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88539 ⟨trivial, a88538, trivial⟩

theorem a88540 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88540 ⟨trivial, a88539, trivial⟩

theorem a88541 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2213.g88541 ⟨trivial, a88540, trivial, trivial⟩

theorem a88542 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2213.g88542 ⟨trivial, trivial, trivial, trivial⟩

theorem a88543 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88543 ⟨trivial, a88542, trivial⟩

theorem a88544 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2213.g88544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88545 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2213.g88545 ⟨a88544, a88543, a88541, trivial⟩

theorem a88546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2213.g88546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88547 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2213.g88547 ⟨a88546, trivial, trivial⟩

theorem a88548 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2213.g88548 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88549 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2213.g88549 ⟨a88548, trivial, trivial, trivial⟩

theorem a88550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2213.g88550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88551 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2213.g88551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a88550, trivial⟩

theorem a88552 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2213.g88552 ⟨a88551, a88549, trivial⟩

theorem a88553 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88553 ⟨trivial, a88552, trivial⟩

theorem a88554 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2213.g88554 ⟨trivial, trivial, trivial⟩

theorem a88555 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2213.g88555 ⟨trivial, trivial, trivial, trivial⟩

theorem a88556 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2213.g88556 ⟨trivial, a88555, trivial⟩

theorem a88557 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2213.g88557 ⟨trivial, a88556, trivial, trivial, trivial, a88554, trivial⟩

theorem a88558 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2213.g88558 ⟨a88557, a88553, a88547, trivial⟩

theorem a88559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2213.g88559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88560 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2214.g88560 ⟨a88559, trivial, trivial⟩

theorem a88561 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2214.g88561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88562 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2214.g88562 ⟨a88561, trivial, trivial, trivial⟩

theorem a88563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2214.g88563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88564 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2214.g88564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a88563, trivial⟩

theorem a88565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2214.g88565 ⟨a88564, a88562, trivial⟩

theorem a88566 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2214.g88566 ⟨trivial, a88565, trivial⟩

theorem a88567 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2214.g88567 ⟨trivial, trivial, trivial, trivial⟩

theorem a88568 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2214.g88568 ⟨trivial, trivial, trivial⟩

theorem a88569 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2214.g88569 ⟨trivial, a88568, trivial⟩

theorem a88570 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2214.g88570 ⟨trivial, trivial, trivial, trivial⟩

theorem a88571 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2214.g88571 ⟨trivial, a88570, trivial⟩

theorem a88572 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2214.g88572 ⟨trivial, a88571, a88569, trivial, trivial, a88567, trivial⟩

theorem a88573 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2214.g88573 ⟨a88572, a88566, a88560, trivial⟩

theorem a88574 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2214.g88574 ⟨trivial, a88573, trivial⟩

theorem a88575 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2214.g88575 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88576 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2214.g88576 ⟨trivial, trivial, trivial, trivial⟩

theorem a88577 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2214.g88577 ⟨trivial, a88576, trivial⟩

theorem a88578 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2214.g88578 ⟨trivial, a88577, trivial, trivial, trivial⟩

theorem a88579 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2214.g88579 ⟨trivial, a88578, trivial⟩

theorem a88580 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2214.g88580 ⟨trivial, a88579, trivial, trivial, trivial, a88575, trivial⟩

theorem a88581 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2214.g88581 ⟨a88580, a88574, a88558, trivial⟩

theorem a88582 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2214.g88582 ⟨trivial, a88581, trivial⟩

theorem a88583 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2214.g88583 ⟨trivial, trivial, trivial, trivial⟩

theorem a88584 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2214.g88584 ⟨trivial, trivial, a88583, trivial⟩

theorem a88585 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2214.g88585 ⟨a88584, a88582, a88545, trivial⟩

theorem a88586 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2214.g88586 ⟨trivial, trivial, trivial⟩

theorem a88587 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2214.g88587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2214.g88588 ⟨a88587, a88586, trivial⟩

theorem a88589 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2214.g88589 ⟨trivial, trivial, trivial, trivial⟩

theorem a88590 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2214.g88590 ⟨trivial, a88589, trivial⟩

theorem a88591 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2214.g88591 ⟨trivial, a88590, trivial, trivial, trivial, trivial⟩

theorem a88592 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2214.g88592 ⟨a88591, a88588, trivial⟩

theorem a88593 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2214.g88593 ⟨trivial, trivial, trivial⟩

theorem a88594 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2214.g88594 ⟨trivial, a88593, trivial, trivial, trivial, trivial⟩

theorem a88595 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2214.g88595 ⟨a88594, trivial, trivial, trivial⟩

theorem a88596 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2214.g88596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2214.g88597 ⟨a88596, a88595, trivial⟩

theorem a88598 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2214.g88598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88599 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2214.g88599 ⟨a88598, a88597, trivial⟩

theorem a88600 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88600 ⟨trivial, a88599, trivial⟩

theorem a88601 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2215.g88601 ⟨trivial, trivial, trivial, trivial⟩

theorem a88602 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2215.g88602 ⟨trivial, trivial, trivial, trivial⟩

theorem a88603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2215.g88603 ⟨trivial, trivial, trivial, trivial⟩

theorem a88604 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88604 ⟨trivial, a88603, trivial⟩

theorem a88605 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2215.g88605 ⟨trivial, a88604, a88602, trivial⟩

theorem a88606 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88606 ⟨trivial, a88605, trivial⟩

theorem a88607 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2215.g88607 ⟨trivial, a88606, trivial, trivial, trivial, a88601, trivial⟩

theorem a88608 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2215.g88608 ⟨a88607, a88600, a88592, trivial⟩

theorem a88609 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88609 ⟨trivial, a88608, trivial⟩

theorem a88610 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2215.g88610 ⟨trivial, trivial, trivial, trivial⟩

theorem a88611 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88611 ⟨trivial, a88610, trivial⟩

theorem a88612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88612 ⟨trivial, a88611, trivial⟩

theorem a88613 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2215.g88613 ⟨trivial, a88612, trivial, trivial⟩

theorem a88614 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2215.g88614 ⟨trivial, trivial, trivial⟩

theorem a88615 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2215.g88615 ⟨trivial, trivial, a88614, trivial⟩

theorem a88616 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88616 ⟨trivial, a88615, trivial⟩

theorem a88617 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2215.g88617 ⟨trivial, a88616, trivial, a88613, trivial⟩

theorem a88618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2215.g88618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88619 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88619 ⟨trivial, a88618, trivial⟩

theorem a88620 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2215.g88620 ⟨trivial, a88619, trivial, trivial⟩

theorem a88621 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2215.g88621 ⟨a88620, trivial⟩

theorem a88622 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2215.g88622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2215.g88623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88624 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88624 ⟨trivial, a88623, trivial⟩

theorem a88625 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2215.g88625 ⟨trivial, a88624, a88622, trivial⟩

theorem a88626 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2215.g88626 ⟨a88625, trivial⟩

theorem a88627 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2215.g88627 ⟨trivial, a88626, a88621, trivial, trivial⟩

theorem a88628 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2215.g88628 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88629 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2215.g88629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88630 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2215.g88630 ⟨trivial, trivial, trivial, trivial⟩

theorem a88631 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2215.g88631 ⟨trivial, a88630, a88629, trivial⟩

theorem a88632 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88632 ⟨trivial, a88631, trivial⟩

theorem a88633 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2215.g88633 ⟨trivial, a88632, trivial, trivial, trivial⟩

theorem a88634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2215.g88634 ⟨trivial, trivial, trivial, trivial⟩

theorem a88635 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2215.g88635 ⟨trivial, a88634, trivial, trivial⟩

theorem a88636 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2215.g88636 ⟨trivial, trivial, trivial, trivial⟩

theorem a88637 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2215.g88637 ⟨trivial, a88636, trivial⟩

theorem a88638 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2215.g88638 ⟨trivial, a88637, trivial, trivial⟩

theorem a88639 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2215.g88639 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
