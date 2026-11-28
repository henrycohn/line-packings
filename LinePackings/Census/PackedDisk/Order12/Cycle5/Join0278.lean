module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1112
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1113
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1114
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1115
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0277

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a44480 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1112.g44480 ⟨trivial, trivial, a44479, trivial⟩

theorem a44481 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1112.g44481 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44482 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44482 ⟨trivial, a44481, trivial⟩

theorem a44483 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44483 ⟨trivial, a44482, trivial⟩

theorem a44484 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1112.g44484 ⟨trivial, a44483, trivial, trivial, trivial, trivial, trivial, a44480, trivial⟩

theorem a44485 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1112.g44485 ⟨a44484, a44477, trivial, trivial⟩

theorem a44486 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44486 ⟨trivial, a44485, trivial⟩

theorem a44487 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1112.g44487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44488 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44488 ⟨trivial, a44487, trivial⟩

theorem a44489 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44489 ⟨trivial, a44488, trivial⟩

theorem a44490 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1112.g44490 ⟨trivial, a44489, trivial, trivial, trivial⟩

theorem a44491 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44491 ⟨trivial, a44490, trivial⟩

theorem a44492 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1112.g44492 ⟨trivial, a44491, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44493 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block1112.g44493 ⟨a44492, a44486, a44475, trivial, trivial, trivial⟩

theorem a44494 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1112.g44494 ⟨a44493, trivial, trivial⟩

theorem a44495 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1112.g44495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44496 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1112.g44496 ⟨a44495, trivial, trivial⟩

theorem a44497 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1112.g44497 ⟨trivial, trivial, trivial, trivial⟩

theorem a44498 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1112.g44498 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44499 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1112.g44499 ⟨trivial, trivial, a44498, trivial⟩

theorem a44500 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1112.g44500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a44499, trivial⟩

theorem a44501 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1112.g44501 ⟨a44500, a44497, trivial, trivial⟩

theorem a44502 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44502 ⟨trivial, a44501, trivial⟩

theorem a44503 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1112.g44503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44504 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44504 ⟨trivial, a44503, trivial⟩

theorem a44505 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1112.g44505 ⟨trivial, a44504, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44506 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1112.g44506 ⟨a44505, a44502, trivial, trivial⟩

theorem a44507 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44507 ⟨trivial, a44506, trivial⟩

theorem a44508 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1112.g44508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44509 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44509 ⟨trivial, a44508, trivial⟩

theorem a44510 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1112.g44510 ⟨trivial, a44509, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1112.g44511 ⟨a44510, a44507, trivial, trivial, a44496, trivial⟩

theorem a44512 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1112.g44512 ⟨a44511, a44494, trivial⟩

theorem a44513 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1112.g44513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44514 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1112.g44514 ⟨a44513, trivial, trivial⟩

theorem a44515 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1112.g44515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44516 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1112.g44516 ⟨a44515, trivial, trivial⟩

theorem a44517 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1112.g44517 ⟨trivial, a44516, trivial⟩

theorem a44518 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1112.g44518 ⟨trivial, a44517, a44514, trivial⟩

theorem a44519 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1112.g44519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44520 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1113.g44520 ⟨a44519, trivial, trivial, trivial⟩

theorem a44521 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44521 ⟨trivial, a44520, trivial⟩

theorem a44522 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1113.g44522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44523 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1113.g44523 ⟨a44522, a44521, trivial, trivial⟩

theorem a44524 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1113.g44524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1113.g44525 ⟨a44524, trivial, trivial, trivial⟩

theorem a44526 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44526 ⟨trivial, a44525, trivial⟩

theorem a44527 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1113.g44527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1113.g44528 ⟨a44527, a44526, trivial, trivial⟩

theorem a44529 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44529 ⟨trivial, a44528, trivial⟩

theorem a44530 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1113.g44530 ⟨trivial, a44529, a44523, trivial⟩

theorem a44531 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44531 ⟨trivial, a44530, trivial⟩

theorem a44532 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1113.g44532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44533 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1113.g44533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44534 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44534 ⟨trivial, a44533, trivial⟩

theorem a44535 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1113.g44535 ⟨trivial, a44534, trivial, trivial, trivial⟩

theorem a44536 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44536 ⟨trivial, a44535, trivial⟩

theorem a44537 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1113.g44537 ⟨trivial, a44536, trivial, trivial, trivial, trivial, a44532, trivial⟩

theorem a44538 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1113.g44538 ⟨a44537, a44531, trivial, trivial, a44518, trivial⟩

theorem a44539 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1113.g44539 ⟨a44538, a44512, trivial⟩

theorem a44540 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1113.g44540 ⟨trivial, trivial, trivial⟩

theorem a44541 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1113.g44541 ⟨a44540, trivial⟩

theorem a44542 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1113.g44542 ⟨a44541, a44539, trivial⟩

theorem a44543 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1113.g44543 ⟨trivial, trivial, trivial, trivial⟩

theorem a44544 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44544 ⟨trivial, a44543, trivial⟩

theorem a44545 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1113.g44545 ⟨trivial, a44544, trivial, trivial, trivial, trivial⟩

theorem a44546 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1113.g44546 ⟨a44545, trivial, trivial⟩

theorem a44547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1113.g44547 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44548 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1113.g44548 ⟨a44547, a44546, trivial⟩

theorem a44549 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1113.g44549 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44550 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44550 ⟨trivial, a44549, trivial⟩

theorem a44551 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44551 ⟨trivial, a44550, trivial⟩

theorem a44552 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1113.g44552 ⟨trivial, trivial, a44551, trivial, trivial, trivial, trivial⟩

theorem a44553 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1113.g44553 ⟨a44552, trivial, trivial⟩

theorem a44554 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44554 ⟨trivial, a44553, trivial⟩

theorem a44555 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44555 ⟨trivial, a44554, trivial⟩

theorem a44556 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1113.g44556 ⟨trivial, trivial, trivial, trivial⟩

theorem a44557 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1113.g44557 ⟨trivial, trivial, a44556, trivial⟩

theorem a44558 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1113.g44558 ⟨trivial, a44557, trivial⟩

theorem a44559 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1113.g44559 ⟨trivial, a44558, trivial, trivial, trivial, trivial, trivial⟩

theorem a44560 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1114.g44560 ⟨a44559, a44555, a44548, trivial⟩

theorem a44561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1114.g44561 ⟨trivial, trivial, trivial, trivial⟩

theorem a44562 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44562 ⟨trivial, a44561, trivial⟩

theorem a44563 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1114.g44563 ⟨trivial, a44562, trivial, trivial⟩

theorem a44564 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1114.g44564 ⟨trivial, trivial, trivial, trivial⟩

theorem a44565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1114.g44565 ⟨trivial, trivial, trivial, trivial⟩

theorem a44566 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44566 ⟨trivial, a44565, trivial⟩

theorem a44567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1114.g44567 ⟨trivial, a44566, a44564, trivial⟩

theorem a44568 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44568 ⟨trivial, a44567, trivial⟩

theorem a44569 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1114.g44569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44570 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1114.g44570 ⟨a44569, a44568, a44563, trivial⟩

theorem a44571 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1114.g44571 ⟨a44570, trivial⟩

theorem a44572 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1114.g44572 ⟨trivial, trivial, trivial, trivial⟩

theorem a44573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1114.g44573 ⟨a44572, trivial, trivial⟩

theorem a44574 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1114.g44574 ⟨trivial, trivial, trivial, trivial⟩

theorem a44575 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1114.g44575 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44576 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44576 ⟨trivial, a44575, trivial⟩

theorem a44577 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 43 Block1114.g44577 ⟨trivial, a44576, trivial, a44574, trivial, trivial, trivial⟩

theorem a44578 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1114.g44578 ⟨a44577, a44573, trivial, trivial⟩

theorem a44579 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1114.g44579 ⟨trivial, trivial, trivial, trivial⟩

theorem a44580 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44580 ⟨trivial, a44579, trivial⟩

theorem a44581 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44581 ⟨trivial, a44580, trivial⟩

theorem a44582 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1114.g44582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44583 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1114.g44583 ⟨trivial, trivial, trivial, a44582, trivial⟩

theorem a44584 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1114.g44584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a44583, trivial⟩

theorem a44585 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1114.g44585 ⟨a44584, a44581, trivial, trivial, trivial⟩

theorem a44586 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44586 ⟨trivial, a44585, trivial⟩

theorem a44587 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44587 ⟨trivial, a44586, trivial⟩

theorem a44588 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1114.g44588 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44589 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1114.g44589 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44590 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44590 ⟨trivial, a44589, trivial⟩

theorem a44591 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44591 ⟨trivial, a44590, trivial⟩

theorem a44592 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1114.g44592 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44593 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44593 ⟨trivial, a44592, trivial⟩

theorem a44594 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1114.g44594 ⟨trivial, a44593, a44591, trivial, trivial, trivial, trivial, a44588, trivial⟩

theorem a44595 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1114.g44595 ⟨a44594, a44587, trivial, trivial⟩

theorem a44596 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1114.g44596 ⟨trivial, a44595, trivial⟩

theorem a44597 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1114.g44597 ⟨trivial, trivial, trivial, trivial⟩

theorem a44598 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1114.g44598 ⟨trivial, a44597, trivial, trivial⟩

theorem a44599 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1114.g44599 ⟨trivial, trivial, trivial, trivial⟩

theorem a44600 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1115.g44600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44601 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1115.g44601 ⟨a44600, trivial, trivial, trivial, trivial⟩

theorem a44602 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44602 ⟨trivial, a44601, trivial⟩

theorem a44603 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1115.g44603 ⟨trivial, a44602, a44599, trivial, trivial⟩

theorem a44604 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44604 ⟨trivial, a44603, trivial⟩

theorem a44605 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1115.g44605 ⟨trivial, a44604, trivial, trivial, trivial, a44598, trivial⟩

theorem a44606 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1115.g44606 ⟨a44605, a44596, a44578, trivial⟩

theorem a44607 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1115.g44607 ⟨trivial, trivial, trivial⟩

theorem a44608 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1115.g44608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44609 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1115.g44609 ⟨trivial, trivial, trivial, a44608, trivial⟩

theorem a44610 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1115.g44610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a44609, trivial⟩

theorem a44611 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1115.g44611 ⟨a44610, a44607, trivial, trivial, trivial⟩

theorem a44612 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44612 ⟨trivial, a44611, trivial⟩

theorem a44613 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44613 ⟨trivial, a44612, trivial⟩

theorem a44614 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1115.g44614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44615 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44615 ⟨trivial, a44614, trivial⟩

theorem a44616 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44616 ⟨trivial, a44615, trivial⟩

theorem a44617 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1115.g44617 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44618 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44618 ⟨trivial, a44617, trivial⟩

theorem a44619 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1115.g44619 ⟨trivial, a44618, a44616, trivial, trivial, trivial, trivial, trivial⟩

theorem a44620 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1115.g44620 ⟨a44619, a44613, trivial, trivial⟩

theorem a44621 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1115.g44621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1115.g44622 ⟨a44621, trivial, trivial, trivial, trivial⟩

theorem a44623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44623 ⟨trivial, a44622, trivial⟩

theorem a44624 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44624 ⟨trivial, a44623, trivial⟩

theorem a44625 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1115.g44625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44626 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1115.g44626 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44627 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44627 ⟨trivial, a44626, trivial⟩

theorem a44628 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44628 ⟨trivial, a44627, trivial⟩

theorem a44629 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 222 Block1115.g44629 ⟨trivial, trivial, a44628, trivial, trivial, trivial, trivial, a44625, trivial⟩

theorem a44630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1115.g44630 ⟨a44629, a44624, trivial, trivial⟩

theorem a44631 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44631 ⟨trivial, a44630, trivial⟩

theorem a44632 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1115.g44632 ⟨trivial, trivial, trivial⟩

theorem a44633 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1115.g44633 ⟨trivial, a44632, trivial, trivial, trivial⟩

theorem a44634 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44634 ⟨trivial, a44633, trivial⟩

theorem a44635 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44635 ⟨trivial, a44634, trivial⟩

theorem a44636 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1115.g44636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44637 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44637 ⟨trivial, a44636, trivial⟩

theorem a44638 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1115.g44638 ⟨trivial, a44637, trivial, trivial, trivial⟩

theorem a44639 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1115.g44639 ⟨trivial, a44638, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
