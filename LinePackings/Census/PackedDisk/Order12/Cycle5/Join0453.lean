module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1812
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1813
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1814
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1815
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0452

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a72480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1812.g72480 ⟨a72479, a72478, trivial⟩

theorem a72481 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1812.g72481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72482 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1812.g72482 ⟨a72481, trivial, trivial⟩

theorem a72483 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1812.g72483 ⟨trivial, trivial, a72482, trivial⟩

theorem a72484 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1812.g72484 ⟨trivial, trivial, trivial, trivial⟩

theorem a72485 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1812.g72485 ⟨trivial, a72484, trivial⟩

theorem a72486 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1812.g72486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72487 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1812.g72487 ⟨a72486, a72485, trivial, trivial, trivial⟩

theorem a72488 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1812.g72488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72489 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1812.g72489 ⟨trivial, a72488, trivial⟩

theorem a72490 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1812.g72490 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72491 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1812.g72491 ⟨a72490, a72489, a72487, trivial⟩

theorem a72492 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1812.g72492 ⟨a72491, trivial⟩

theorem a72493 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1812.g72493 ⟨trivial, a72492, trivial, trivial⟩

theorem a72494 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1812.g72494 ⟨trivial, trivial, a72493, trivial⟩

theorem a72495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1812.g72495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72496 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1812.g72496 ⟨a72495, trivial, trivial⟩

theorem a72497 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1812.g72497 ⟨trivial, a72496, trivial⟩

theorem a72498 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1812.g72498 ⟨trivial, a72497, trivial⟩

theorem a72499 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1812.g72499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72500 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1812.g72500 ⟨trivial, trivial, trivial, trivial⟩

theorem a72501 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1812.g72501 ⟨a72500, trivial⟩

theorem a72502 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1812.g72502 ⟨trivial, a72501, trivial, trivial⟩

theorem a72503 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1812.g72503 ⟨trivial, trivial, trivial, trivial⟩

theorem a72504 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1812.g72504 ⟨trivial, a72503, trivial⟩

theorem a72505 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1812.g72505 ⟨trivial, a72504, trivial, trivial⟩

theorem a72506 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1812.g72506 ⟨trivial, trivial, trivial, trivial⟩

theorem a72507 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1812.g72507 ⟨trivial, a72506, trivial⟩

theorem a72508 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1812.g72508 ⟨trivial, a72507, a72505, trivial⟩

theorem a72509 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1812.g72509 ⟨trivial, a72508, trivial⟩

theorem a72510 : GoodAt (mkPar 12 5) tab12 [7, 5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1812.g72510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72511 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1812.g72511 ⟨a72510, a72509, trivial, a72502, trivial, trivial, trivial, a72499, trivial⟩

theorem a72512 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1812.g72512 ⟨a72511, a72498, a72494, trivial, trivial, a72483, trivial⟩

theorem a72513 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1812.g72513 ⟨a72512, trivial, trivial, a72480, trivial⟩

theorem a72514 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1812.g72514 ⟨a72513, a72475, trivial⟩

theorem a72515 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1812.g72515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72516 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1812.g72516 ⟨a72515, trivial, trivial, trivial⟩

theorem a72517 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1812.g72517 ⟨a72516, trivial, trivial⟩

theorem a72518 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1812.g72518 ⟨trivial, a72517, trivial⟩

theorem a72519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1812.g72519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72520 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1813.g72520 ⟨a72519, trivial, trivial⟩

theorem a72521 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1813.g72521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1813.g72522 ⟨a72521, a72520, trivial⟩

theorem a72523 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1813.g72523 ⟨trivial, a72522, trivial⟩

theorem a72524 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1813.g72524 ⟨trivial, trivial, trivial⟩

theorem a72525 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1813.g72525 ⟨trivial, trivial, a72524, trivial⟩

theorem a72526 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1813.g72526 ⟨trivial, a72525, trivial⟩

theorem a72527 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1813.g72527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72528 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1813.g72528 ⟨a72527, a72526, trivial, trivial, trivial, trivial, trivial⟩

theorem a72529 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1813.g72529 ⟨a72528, a72523, a72518, trivial⟩

theorem a72530 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1813.g72530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72531 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1813.g72531 ⟨trivial, a72530, trivial⟩

theorem a72532 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1813.g72532 ⟨trivial, a72531, trivial, trivial, trivial, trivial, trivial⟩

theorem a72533 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1813.g72533 ⟨a72532, trivial, trivial, trivial⟩

theorem a72534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1813.g72534 ⟨a72533, trivial, trivial⟩

theorem a72535 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1813.g72535 ⟨trivial, a72534, trivial⟩

theorem a72536 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1813.g72536 ⟨trivial, trivial, trivial⟩

theorem a72537 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1813.g72537 ⟨trivial, a72536, trivial⟩

theorem a72538 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1813.g72538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72539 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1813.g72539 ⟨a72538, a72537, trivial, trivial, trivial, trivial⟩

theorem a72540 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1813.g72540 ⟨a72539, a72535, trivial⟩

theorem a72541 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1813.g72541 ⟨trivial, a72540, trivial⟩

theorem a72542 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1813.g72542 ⟨trivial, trivial, trivial, trivial⟩

theorem a72543 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1813.g72543 ⟨trivial, a72542, trivial⟩

theorem a72544 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1813.g72544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72545 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1813.g72545 ⟨a72544, a72543, trivial, trivial, trivial⟩

theorem a72546 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1813.g72546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72547 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1813.g72547 ⟨a72546, trivial, trivial, trivial⟩

theorem a72548 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1813.g72548 ⟨trivial, a72547, trivial⟩

theorem a72549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1813.g72549 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72550 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1813.g72550 ⟨a72549, trivial⟩

theorem a72551 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1813.g72551 ⟨trivial, a72550, trivial, trivial⟩

theorem a72552 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1813.g72552 ⟨trivial, trivial, a72551, trivial⟩

theorem a72553 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 495 Block1813.g72553 ⟨trivial, trivial, trivial, trivial, a72552, trivial, trivial, trivial, trivial, trivial⟩

theorem a72554 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1813.g72554 ⟨a72553, a72548, trivial, trivial, trivial, trivial, trivial, a72545, trivial⟩

theorem a72555 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1813.g72555 ⟨a72554, a72541, trivial, trivial, a72529, trivial⟩

theorem a72556 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1813.g72556 ⟨a72555, a72514, trivial⟩

theorem a72557 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1813.g72557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72558 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1813.g72558 ⟨a72557, trivial, trivial⟩

theorem a72559 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1813.g72559 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72560 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1814.g72560 ⟨a72559, a72558, trivial⟩

theorem a72561 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72561 ⟨trivial, a72560, trivial⟩

theorem a72562 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1814.g72562 ⟨a72561, a72556, trivial⟩

theorem a72563 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1814.g72563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1814.g72564 ⟨a72563, trivial, trivial⟩

theorem a72565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1814.g72565 ⟨a72564, trivial, trivial⟩

theorem a72566 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1814.g72566 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72567 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1814.g72567 ⟨a72566, trivial⟩

theorem a72568 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1814.g72568 ⟨trivial, a72567, trivial, trivial, trivial, trivial⟩

theorem a72569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1814.g72569 ⟨a72568, trivial, trivial, trivial⟩

theorem a72570 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1814.g72570 ⟨trivial, trivial, a72569, trivial⟩

theorem a72571 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1814.g72571 ⟨trivial, trivial, a72570, trivial⟩

theorem a72572 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72572 ⟨trivial, a72571, trivial⟩

theorem a72573 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72573 ⟨trivial, a72572, trivial⟩

theorem a72574 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1814.g72574 ⟨trivial, trivial, trivial, trivial⟩

theorem a72575 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72575 ⟨trivial, a72574, trivial⟩

theorem a72576 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72576 ⟨trivial, a72575, trivial⟩

theorem a72577 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72577 ⟨trivial, a72576, trivial⟩

theorem a72578 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1814.g72578 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72579 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1814.g72579 ⟨trivial, trivial, trivial, trivial⟩

theorem a72580 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72580 ⟨trivial, a72579, trivial⟩

theorem a72581 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1814.g72581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72582 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 55 Block1814.g72582 ⟨a72581, a72580, trivial, trivial, a72578, trivial, trivial, trivial, trivial⟩

theorem a72583 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1814.g72583 ⟨a72582, a72577, trivial, trivial, a72573, trivial⟩

theorem a72584 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1814.g72584 ⟨a72583, a72565, trivial⟩

theorem a72585 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1814.g72585 ⟨trivial, trivial, trivial⟩

theorem a72586 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1814.g72586 ⟨trivial, trivial, trivial, trivial⟩

theorem a72587 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1814.g72587 ⟨trivial, trivial, trivial⟩

theorem a72588 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72588 ⟨trivial, a72587, trivial⟩

theorem a72589 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1814.g72589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72590 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1814.g72590 ⟨a72589, a72588, trivial, trivial, a72586, trivial⟩

theorem a72591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1814.g72591 ⟨a72590, a72585, trivial⟩

theorem a72592 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72592 ⟨trivial, a72591, trivial⟩

theorem a72593 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1814.g72593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72594 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1814.g72594 ⟨a72593, trivial, trivial, trivial⟩

theorem a72595 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1814.g72595 ⟨trivial, trivial, trivial⟩

theorem a72596 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72596 ⟨trivial, a72595, trivial⟩

theorem a72597 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1814.g72597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72598 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1814.g72598 ⟨a72597, a72596, trivial, trivial⟩

theorem a72599 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1814.g72599 ⟨trivial, a72598, trivial⟩

theorem a72600 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1815.g72600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72601 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1815.g72601 ⟨a72600, a72599, trivial, trivial, trivial, trivial, a72594, trivial⟩

theorem a72602 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1815.g72602 ⟨a72601, a72592, a72584, trivial⟩

theorem a72603 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1815.g72603 ⟨trivial, trivial, trivial⟩

theorem a72604 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1815.g72604 ⟨trivial, trivial, trivial⟩

theorem a72605 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1815.g72605 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72606 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1815.g72606 ⟨a72605, a72604, trivial⟩

theorem a72607 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1815.g72607 ⟨trivial, a72606, trivial⟩

theorem a72608 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1815.g72608 ⟨trivial, a72607, trivial, a72603, trivial⟩

theorem a72609 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1815.g72609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72610 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1815.g72610 ⟨trivial, trivial, a72609, trivial⟩

theorem a72611 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1815.g72611 ⟨a72610, trivial⟩

theorem a72612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1815.g72612 ⟨trivial, a72611, trivial, trivial, trivial⟩

theorem a72613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1815.g72613 ⟨a72612, trivial, trivial⟩

theorem a72614 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1815.g72614 ⟨a72613, trivial⟩

theorem a72615 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1815.g72615 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72616 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1815.g72616 ⟨a72615, trivial, trivial⟩

theorem a72617 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1815.g72617 ⟨a72616, a72614, trivial⟩

theorem a72618 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1815.g72618 ⟨trivial, trivial, trivial⟩

theorem a72619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1815.g72619 ⟨trivial, a72618, trivial⟩

theorem a72620 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1815.g72620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72621 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1815.g72621 ⟨a72620, trivial, trivial⟩

theorem a72622 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1815.g72622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72623 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1815.g72623 ⟨a72622, a72621, trivial⟩

theorem a72624 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1815.g72624 ⟨trivial, a72623, trivial⟩

theorem a72625 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1815.g72625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72626 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1815.g72626 ⟨trivial, trivial, trivial, a72625, trivial⟩

theorem a72627 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1815.g72627 ⟨trivial, trivial, trivial, trivial⟩

theorem a72628 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1815.g72628 ⟨trivial, a72627, trivial⟩

theorem a72629 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 87 Block1815.g72629 ⟨trivial, a72628, trivial, a72626, trivial, trivial, trivial, trivial⟩

theorem a72630 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1815.g72630 ⟨a72629, a72624, trivial, trivial, a72619, trivial⟩

theorem a72631 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1815.g72631 ⟨a72630, a72617, trivial⟩

theorem a72632 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1815.g72632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1815.g72633 ⟨a72632, trivial, trivial, trivial⟩

theorem a72634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1815.g72634 ⟨a72633, trivial, trivial⟩

theorem a72635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1815.g72635 ⟨trivial, a72634, trivial⟩

theorem a72636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1815.g72636 ⟨trivial, trivial, trivial, trivial⟩

theorem a72637 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1815.g72637 ⟨trivial, trivial, trivial⟩

theorem a72638 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1815.g72638 ⟨trivial, a72637, trivial⟩

theorem a72639 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1815.g72639 ⟨trivial, a72638, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
