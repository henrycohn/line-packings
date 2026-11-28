module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0688
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0689
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0690
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0691
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0168
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0169
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0171

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a27520 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0688.g27520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27521 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0688.g27521 ⟨a27520, trivial, a27519, trivial, trivial⟩

theorem a27522 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0688.g27522 ⟨trivial, a27521, trivial⟩

theorem a27523 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0688.g27523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27524 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0688.g27524 ⟨a27523, a27522, trivial, a27518, trivial, trivial⟩

theorem a27525 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0688.g27525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27526 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0688.g27526 ⟨a27525, trivial, trivial, trivial, trivial, trivial⟩

theorem a27527 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0688.g27527 ⟨trivial, a27526, trivial⟩

theorem a27528 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0688.g27528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27529 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0688.g27529 ⟨a27528, a27527, trivial, trivial, trivial, trivial, trivial⟩

theorem a27530 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0688.g27530 ⟨trivial, a27529, trivial⟩

theorem a27531 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0688.g27531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27532 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0688.g27532 ⟨a27531, a27530, trivial, trivial, trivial, trivial, a27524, trivial⟩

theorem a27533 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0688.g27533 ⟨a27532, a27517, a27478, trivial, trivial, trivial, a27470, trivial⟩

theorem a27534 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0688.g27534 ⟨a27533, a27426, a27189, trivial, trivial, a27169, trivial⟩

theorem a27535 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0688.g27535 ⟨a27534, a26971, trivial, trivial⟩

theorem a27536 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0688.g27536 ⟨trivial, trivial, trivial, trivial⟩

theorem a27537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0688.g27537 ⟨trivial, a27536, trivial⟩

theorem a27538 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0688.g27538 ⟨a27537, trivial⟩

theorem a27539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0688.g27539 ⟨trivial, trivial, trivial, trivial⟩

theorem a27540 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0688.g27540 ⟨trivial, trivial, trivial, trivial⟩

theorem a27541 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0688.g27541 ⟨trivial, a27540, trivial⟩

theorem a27542 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0688.g27542 ⟨trivial, a27541, a27539, trivial⟩

theorem a27543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0688.g27543 ⟨a27542, a27538, trivial⟩

theorem a27544 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0688.g27544 ⟨trivial, trivial, trivial⟩

theorem a27545 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0688.g27545 ⟨trivial, trivial, trivial⟩

theorem a27546 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0688.g27546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27547 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0688.g27547 ⟨a27546, trivial, a27545, trivial⟩

theorem a27548 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0688.g27548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27549 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0688.g27549 ⟨trivial, trivial, trivial, trivial, trivial, a27548, trivial⟩

theorem a27550 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0688.g27550 ⟨a27549, trivial, trivial, trivial, trivial, a27547, trivial⟩

theorem a27551 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0688.g27551 ⟨a27550, a27544, trivial, trivial⟩

theorem a27552 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0688.g27552 ⟨trivial, a27551, trivial⟩

theorem a27553 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0688.g27553 ⟨trivial, trivial, trivial, trivial⟩

theorem a27554 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0688.g27554 ⟨a27553, a27552, trivial⟩

theorem a27555 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0688.g27555 ⟨trivial, trivial, trivial⟩

theorem a27556 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0688.g27556 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27557 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0688.g27557 ⟨trivial, a27556, trivial⟩

theorem a27558 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0688.g27558 ⟨trivial, trivial, a27557, trivial⟩

theorem a27559 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0688.g27559 ⟨trivial, trivial, trivial, trivial⟩

theorem a27560 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27560 ⟨trivial, a27559, trivial⟩

theorem a27561 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0689.g27561 ⟨trivial, a27560, trivial, trivial, trivial, trivial, trivial, a27558, trivial⟩

theorem a27562 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0689.g27562 ⟨a27561, trivial, a27555, trivial, trivial⟩

theorem a27563 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0689.g27563 ⟨trivial, trivial, trivial⟩

theorem a27564 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27564 ⟨trivial, a27563, trivial⟩

theorem a27565 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0689.g27565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27566 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0689.g27566 ⟨a27565, a27564, trivial, trivial, trivial⟩

theorem a27567 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27567 ⟨trivial, a27566, trivial⟩

theorem a27568 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27568 ⟨trivial, a27567, trivial⟩

theorem a27569 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0689.g27569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27570 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0689.g27570 ⟨a27569, trivial, trivial, trivial⟩

theorem a27571 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0689.g27571 ⟨a27570, trivial⟩

theorem a27572 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0689.g27572 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27573 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0689.g27573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27572, trivial⟩

theorem a27574 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0689.g27574 ⟨a27573, a27571, a27568, trivial, trivial, trivial, a27562, trivial⟩

theorem a27575 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0689.g27575 ⟨a27574, a27554, trivial, trivial⟩

theorem a27576 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0689.g27576 ⟨trivial, trivial, trivial, trivial⟩

theorem a27577 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27577 ⟨trivial, a27576, trivial⟩

theorem a27578 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0689.g27578 ⟨a27577, a27575, trivial⟩

theorem a27579 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0689.g27579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27580 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0689.g27580 ⟨a27579, trivial, trivial, trivial⟩

theorem a27581 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0689.g27581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27582 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0689.g27582 ⟨a27581, trivial, trivial, trivial⟩

theorem a27583 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27583 ⟨trivial, a27582, trivial⟩

theorem a27584 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0689.g27584 ⟨trivial, a27583, trivial, a27580, trivial⟩

theorem a27585 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0689.g27585 ⟨a27584, a27578, a27543, trivial⟩

theorem a27586 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0689.g27586 ⟨trivial, trivial, trivial⟩

theorem a27587 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27587 ⟨trivial, a27586, trivial⟩

theorem a27588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0689.g27588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27589 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27589 ⟨trivial, a27588, trivial⟩

theorem a27590 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0689.g27590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27591 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0689.g27591 ⟨a27590, trivial, a27589, trivial⟩

theorem a27592 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0689.g27592 ⟨trivial, trivial, trivial⟩

theorem a27593 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0689.g27593 ⟨trivial, a27592, trivial⟩

theorem a27594 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0689.g27594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27595 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0689.g27595 ⟨trivial, trivial, trivial, trivial, trivial, a27594, trivial⟩

theorem a27596 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0689.g27596 ⟨a27595, a27593, trivial, trivial, trivial, a27591, trivial⟩

theorem a27597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0689.g27597 ⟨a27596, a27587, trivial, trivial⟩

theorem a27598 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0689.g27598 ⟨trivial, trivial, trivial⟩

theorem a27599 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0689.g27599 ⟨trivial, trivial, trivial⟩

theorem a27600 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0690.g27600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27601 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0690.g27601 ⟨a27600, trivial, a27599, trivial⟩

theorem a27602 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0690.g27602 ⟨trivial, trivial, trivial⟩

theorem a27603 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0690.g27603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27604 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0690.g27604 ⟨trivial, trivial, trivial, trivial, trivial, a27603, trivial⟩

theorem a27605 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0690.g27605 ⟨a27604, a27602, trivial, trivial, trivial, a27601, trivial⟩

theorem a27606 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0690.g27606 ⟨a27605, a27598, trivial, trivial⟩

theorem a27607 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27607 ⟨trivial, a27606, trivial⟩

theorem a27608 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0690.g27608 ⟨trivial, trivial, trivial, trivial⟩

theorem a27609 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0690.g27609 ⟨trivial, trivial, trivial, a27608, trivial⟩

theorem a27610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0690.g27610 ⟨a27609, a27607, trivial, a27597, trivial⟩

theorem a27611 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0690.g27611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27612 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27612 ⟨trivial, a27611, trivial⟩

theorem a27613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27613 ⟨trivial, a27612, trivial⟩

theorem a27614 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27614 ⟨trivial, a27613, trivial⟩

theorem a27615 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27615 ⟨trivial, a27614, trivial⟩

theorem a27616 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27616 ⟨trivial, a27615, trivial⟩

theorem a27617 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0690.g27617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27618 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0690.g27618 ⟨a27617, a27616, trivial, trivial⟩

theorem a27619 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0690.g27619 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27620 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0690.g27620 ⟨trivial, trivial, trivial, trivial⟩

theorem a27621 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27621 ⟨trivial, a27620, trivial⟩

theorem a27622 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0690.g27622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27623 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 4 Block0690.g27623 ⟨a27622, a27621, trivial, a27619, a27618, trivial⟩

theorem a27624 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0690.g27624 ⟨a27623, a27610, trivial⟩

theorem a27625 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0690.g27625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27626 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0690.g27626 ⟨a27625, trivial, trivial, trivial, trivial, trivial⟩

theorem a27627 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27627 ⟨trivial, a27626, trivial⟩

theorem a27628 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27628 ⟨trivial, a27627, trivial⟩

theorem a27629 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27629 ⟨trivial, a27628, trivial⟩

theorem a27630 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0690.g27630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27631 ⟨trivial, a27630, trivial⟩

theorem a27632 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27632 ⟨trivial, a27631, trivial⟩

theorem a27633 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27633 ⟨trivial, a27632, trivial⟩

theorem a27634 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27634 ⟨trivial, a27633, trivial⟩

theorem a27635 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0690.g27635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0690.g27636 ⟨a27635, a27634, trivial, a27629, trivial⟩

theorem a27637 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0690.g27637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27638 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27638 ⟨trivial, a27637, trivial⟩

theorem a27639 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0690.g27639 ⟨trivial, a27638, trivial⟩

theorem a27640 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27640 ⟨trivial, a27639, trivial⟩

theorem a27641 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0691.g27641 ⟨trivial, trivial, trivial, trivial, a27640, trivial⟩

theorem a27642 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0691.g27642 ⟨a27641, a27636, trivial⟩

theorem a27643 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0691.g27643 ⟨trivial, trivial, trivial, trivial⟩

theorem a27644 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0691.g27644 ⟨trivial, a27643, trivial, trivial, trivial, trivial⟩

theorem a27645 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0691.g27645 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27646 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27646 ⟨trivial, a27645, trivial⟩

theorem a27647 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0691.g27647 ⟨trivial, a27646, trivial, a27644, trivial⟩

theorem a27648 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27648 ⟨trivial, a27647, trivial⟩

theorem a27649 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0691.g27649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27650 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0691.g27650 ⟨a27649, trivial, a27648, trivial⟩

theorem a27651 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0691.g27651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27652 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27652 ⟨trivial, a27651, trivial⟩

theorem a27653 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0691.g27653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27654 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0691.g27654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27655 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0691.g27655 ⟨trivial, trivial, trivial, a27654, trivial⟩

theorem a27656 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27656 ⟨trivial, a27655, trivial⟩

theorem a27657 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0691.g27657 ⟨trivial, trivial, a27656, trivial⟩

theorem a27658 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27658 ⟨trivial, a27657, trivial⟩

theorem a27659 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0691.g27659 ⟨trivial, trivial, trivial⟩

theorem a27660 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0691.g27660 ⟨trivial, trivial, a27659, trivial⟩

theorem a27661 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0691.g27661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27660, trivial⟩

theorem a27662 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0691.g27662 ⟨a27661, a27658, trivial, a27653, a27652, trivial, trivial, a27650, trivial⟩

theorem a27663 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0691.g27663 ⟨a27662, trivial, a27642, trivial, trivial⟩

theorem a27664 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0691.g27664 ⟨trivial, trivial, trivial⟩

theorem a27665 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0691.g27665 ⟨trivial, trivial, trivial⟩

theorem a27666 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27666 ⟨trivial, a27665, trivial⟩

theorem a27667 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0691.g27667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27668 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0691.g27668 ⟨a27667, a27666, trivial, trivial, trivial⟩

theorem a27669 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0691.g27669 ⟨trivial, trivial, trivial⟩

theorem a27670 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27670 ⟨trivial, a27669, trivial⟩

theorem a27671 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0691.g27671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27672 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0691.g27672 ⟨a27671, a27670, trivial, trivial, trivial⟩

theorem a27673 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0691.g27673 ⟨trivial, a27672, trivial⟩

theorem a27674 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0691.g27674 ⟨trivial, a27673, trivial, a27668, trivial⟩

theorem a27675 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0691.g27675 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27676 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0691.g27676 ⟨a27675, a27674, trivial⟩

theorem a27677 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0691.g27677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27678 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0691.g27678 ⟨a27677, trivial, trivial, trivial⟩

theorem a27679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0691.g27679 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
