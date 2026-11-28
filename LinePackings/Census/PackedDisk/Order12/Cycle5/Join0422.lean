module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1688
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1689
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1690
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1691
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0421

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a67520 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67520 ⟨trivial, a67519, trivial⟩

theorem a67521 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67521 ⟨trivial, a67520, trivial⟩

theorem a67522 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1688.g67522 ⟨a67521, trivial⟩

theorem a67523 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67523 ⟨trivial, a67522, trivial⟩

theorem a67524 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1688.g67524 ⟨trivial, trivial, trivial⟩

theorem a67525 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1688.g67525 ⟨a67524, trivial⟩

theorem a67526 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1688.g67526 ⟨trivial, a67525, trivial, trivial⟩

theorem a67527 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1688.g67527 ⟨a67526, trivial, trivial⟩

theorem a67528 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1688.g67528 ⟨trivial, trivial, trivial⟩

theorem a67529 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1688.g67529 ⟨trivial, trivial, trivial, trivial, a67528, trivial⟩

theorem a67530 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1688.g67530 ⟨a67529, trivial, trivial, trivial⟩

theorem a67531 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1688.g67531 ⟨trivial, trivial, trivial⟩

theorem a67532 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1688.g67532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67533 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1688.g67533 ⟨a67532, a67531, trivial, trivial, trivial⟩

theorem a67534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1688.g67534 ⟨a67533, a67530, trivial⟩

theorem a67535 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1688.g67535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67536 ⟨trivial, a67535, trivial⟩

theorem a67537 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1688.g67537 ⟨trivial, trivial, trivial, trivial⟩

theorem a67538 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1688.g67538 ⟨trivial, trivial, trivial, trivial, trivial, a67537, trivial⟩

theorem a67539 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1688.g67539 ⟨a67538, trivial, trivial, a67536, trivial⟩

theorem a67540 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1688.g67540 ⟨a67539, a67534, trivial⟩

theorem a67541 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1688.g67541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67542 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1688.g67542 ⟨a67541, trivial, trivial⟩

theorem a67543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1688.g67543 ⟨trivial, trivial, trivial⟩

theorem a67544 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67544 ⟨trivial, a67543, trivial⟩

theorem a67545 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1688.g67545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67546 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1688.g67546 ⟨a67545, a67544, a67542, trivial⟩

theorem a67547 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1688.g67547 ⟨trivial, trivial, trivial, trivial⟩

theorem a67548 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67548 ⟨trivial, a67547, trivial⟩

theorem a67549 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67549 ⟨trivial, a67548, trivial⟩

theorem a67550 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1688.g67550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67551 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1688.g67551 ⟨trivial, trivial, trivial, trivial⟩

theorem a67552 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67552 ⟨trivial, a67551, trivial⟩

theorem a67553 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1688.g67553 ⟨trivial, a67552, trivial, trivial, trivial, trivial, a67550, trivial⟩

theorem a67554 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1688.g67554 ⟨a67553, a67549, trivial, trivial, a67546, trivial⟩

theorem a67555 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1688.g67555 ⟨a67554, a67540, trivial⟩

theorem a67556 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1688.g67556 ⟨trivial, trivial, trivial⟩

theorem a67557 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1688.g67557 ⟨trivial, a67556, trivial⟩

theorem a67558 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1688.g67558 ⟨a67557, a67555, trivial⟩

theorem a67559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1688.g67559 ⟨trivial, trivial, trivial⟩

theorem a67560 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1689.g67560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67561 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1689.g67561 ⟨a67560, a67559, trivial, trivial⟩

theorem a67562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67562 ⟨trivial, a67561, trivial⟩

theorem a67563 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67563 ⟨trivial, a67562, trivial⟩

theorem a67564 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1689.g67564 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67565 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1689.g67565 ⟨a67564, a67563, trivial⟩

theorem a67566 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1689.g67566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67567 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67567 ⟨trivial, a67566, trivial⟩

theorem a67568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1689.g67568 ⟨trivial, trivial, trivial⟩

theorem a67569 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1689.g67569 ⟨trivial, trivial, trivial, trivial, a67568, trivial⟩

theorem a67570 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1689.g67570 ⟨a67569, a67567, trivial⟩

theorem a67571 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1689.g67571 ⟨trivial, trivial, trivial⟩

theorem a67572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67572 ⟨trivial, a67571, trivial⟩

theorem a67573 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67573 ⟨trivial, a67572, trivial⟩

theorem a67574 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1689.g67574 ⟨trivial, trivial, trivial, trivial⟩

theorem a67575 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1689.g67575 ⟨trivial, trivial, trivial, trivial⟩

theorem a67576 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67576 ⟨trivial, a67575, trivial⟩

theorem a67577 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1689.g67577 ⟨trivial, a67576, trivial, trivial, trivial, a67574, trivial⟩

theorem a67578 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1689.g67578 ⟨a67577, a67573, a67570, trivial⟩

theorem a67579 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67579 ⟨trivial, a67578, trivial⟩

theorem a67580 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1689.g67580 ⟨trivial, trivial, trivial⟩

theorem a67581 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1689.g67581 ⟨trivial, trivial, a67580, trivial⟩

theorem a67582 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1689.g67582 ⟨trivial, trivial, trivial, trivial⟩

theorem a67583 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1689.g67583 ⟨trivial, trivial, trivial, trivial⟩

theorem a67584 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67584 ⟨trivial, a67583, trivial⟩

theorem a67585 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1689.g67585 ⟨trivial, a67584, trivial, a67582, trivial⟩

theorem a67586 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1689.g67586 ⟨a67585, trivial⟩

theorem a67587 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1689.g67587 ⟨trivial, a67586, trivial, trivial, trivial, a67581, trivial⟩

theorem a67588 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1689.g67588 ⟨a67587, a67579, trivial, trivial, trivial, a67565, trivial⟩

theorem a67589 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1689.g67589 ⟨a67588, a67558, a67527, trivial, trivial⟩

theorem a67590 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1689.g67590 ⟨a67589, trivial, trivial⟩

theorem a67591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1689.g67591 ⟨trivial, trivial, trivial, trivial⟩

theorem a67592 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1689.g67592 ⟨trivial, trivial, trivial, trivial⟩

theorem a67593 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67593 ⟨trivial, a67592, trivial⟩

theorem a67594 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67594 ⟨trivial, a67593, trivial⟩

theorem a67595 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67595 ⟨trivial, a67594, trivial⟩

theorem a67596 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67596 ⟨trivial, a67595, trivial⟩

theorem a67597 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1689.g67597 ⟨trivial, trivial, trivial, trivial⟩

theorem a67598 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1689.g67598 ⟨trivial, a67597, trivial⟩

theorem a67599 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 767 Block1689.g67599 ⟨trivial, a67598, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67600 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1690.g67600 ⟨a67599, a67596, trivial, trivial, trivial, trivial, a67591, trivial⟩

theorem a67601 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1690.g67601 ⟨a67600, trivial, trivial⟩

theorem a67602 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1690.g67602 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67603 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1690.g67603 ⟨a67602, trivial, trivial⟩

theorem a67604 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67604 ⟨trivial, a67603, trivial⟩

theorem a67605 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67605 ⟨trivial, a67604, trivial⟩

theorem a67606 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67606 ⟨trivial, a67605, trivial⟩

theorem a67607 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67607 ⟨trivial, a67606, trivial⟩

theorem a67608 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1690.g67608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67609 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1690.g67609 ⟨a67608, a67607, trivial, trivial⟩

theorem a67610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1690.g67610 ⟨trivial, trivial, trivial⟩

theorem a67611 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67611 ⟨trivial, a67610, trivial⟩

theorem a67612 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1690.g67612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1690.g67613 ⟨a67612, trivial, a67611, trivial⟩

theorem a67614 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67614 ⟨trivial, a67613, trivial⟩

theorem a67615 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1690.g67615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67616 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1690.g67616 ⟨a67615, a67614, trivial, trivial, trivial⟩

theorem a67617 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67617 ⟨trivial, a67616, trivial⟩

theorem a67618 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1690.g67618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67619 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67619 ⟨trivial, a67618, trivial⟩

theorem a67620 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1690.g67620 ⟨trivial, a67619, trivial, trivial, trivial, trivial⟩

theorem a67621 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67621 ⟨trivial, a67620, trivial⟩

theorem a67622 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1690.g67622 ⟨trivial, a67621, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67623 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1690.g67623 ⟨a67622, a67617, trivial, trivial, trivial, a67609, trivial⟩

theorem a67624 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1690.g67624 ⟨a67623, trivial, trivial, a67601, trivial⟩

theorem a67625 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1690.g67625 ⟨a67624, a67590, trivial⟩

theorem a67626 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1690.g67626 ⟨trivial, trivial, trivial⟩

theorem a67627 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67627 ⟨trivial, a67626, trivial⟩

theorem a67628 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1690.g67628 ⟨trivial, a67627, trivial, trivial⟩

theorem a67629 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1690.g67629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67630 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1690.g67630 ⟨a67629, trivial, trivial⟩

theorem a67631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67631 ⟨trivial, a67630, trivial⟩

theorem a67632 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67632 ⟨trivial, a67631, trivial⟩

theorem a67633 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67633 ⟨trivial, a67632, trivial⟩

theorem a67634 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67634 ⟨trivial, a67633, trivial⟩

theorem a67635 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1690.g67635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67636 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 15 Block1690.g67636 ⟨a67635, a67634, a67628, trivial, trivial, trivial, trivial, trivial⟩

theorem a67637 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1690.g67637 ⟨a67636, trivial, trivial⟩

theorem a67638 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1690.g67638 ⟨trivial, trivial, trivial⟩

theorem a67639 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1690.g67639 ⟨trivial, a67638, trivial⟩

theorem a67640 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1691.g67640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67641 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1691.g67641 ⟨a67640, a67639, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1691.g67642 ⟨a67641, trivial, trivial⟩

theorem a67643 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67643 ⟨trivial, a67642, trivial⟩

theorem a67644 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1691.g67644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67645 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1691.g67645 ⟨a67644, trivial, trivial, trivial⟩

theorem a67646 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1691.g67646 ⟨trivial, trivial, trivial⟩

theorem a67647 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67647 ⟨trivial, a67646, trivial⟩

theorem a67648 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1691.g67648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67649 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1691.g67649 ⟨a67648, a67647, trivial, trivial⟩

theorem a67650 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67650 ⟨trivial, a67649, trivial⟩

theorem a67651 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1691.g67651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67652 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1691.g67652 ⟨a67651, a67650, trivial, trivial, trivial, a67645, trivial⟩

theorem a67653 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1691.g67653 ⟨a67652, a67643, a67637, trivial⟩

theorem a67654 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1691.g67654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67655 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1691.g67655 ⟨a67654, trivial, trivial⟩

theorem a67656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67656 ⟨trivial, a67655, trivial⟩

theorem a67657 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1691.g67657 ⟨trivial, trivial, trivial⟩

theorem a67658 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1691.g67658 ⟨trivial, trivial, trivial, a67657, trivial⟩

theorem a67659 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1691.g67659 ⟨a67658, a67656, trivial⟩

theorem a67660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1691.g67660 ⟨trivial, trivial, trivial, trivial⟩

theorem a67661 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1691.g67661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67662 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1691.g67662 ⟨a67661, trivial, trivial, trivial, a67660, trivial⟩

theorem a67663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1691.g67663 ⟨a67662, a67659, trivial⟩

theorem a67664 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67664 ⟨trivial, a67663, trivial⟩

theorem a67665 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1691.g67665 ⟨trivial, trivial, trivial⟩

theorem a67666 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1691.g67666 ⟨trivial, trivial, a67665, trivial⟩

theorem a67667 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67667 ⟨trivial, a67666, trivial⟩

theorem a67668 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1691.g67668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67669 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1691.g67669 ⟨a67668, a67667, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67670 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1691.g67670 ⟨a67669, a67664, trivial, trivial⟩

theorem a67671 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1691.g67671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67672 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1691.g67672 ⟨trivial, trivial, trivial, trivial⟩

theorem a67673 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67673 ⟨trivial, a67672, trivial⟩

theorem a67674 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1691.g67674 ⟨trivial, a67673, trivial, trivial, trivial⟩

theorem a67675 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67675 ⟨trivial, a67674, trivial⟩

theorem a67676 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1691.g67676 ⟨trivial, a67675, trivial, trivial, a67671, trivial⟩

theorem a67677 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1691.g67677 ⟨a67676, a67670, trivial⟩

theorem a67678 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1691.g67678 ⟨trivial, a67677, trivial⟩

theorem a67679 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1691.g67679 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
