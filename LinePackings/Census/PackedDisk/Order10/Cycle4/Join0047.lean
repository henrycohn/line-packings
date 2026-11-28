module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0188
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0189
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0190
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0191
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0046

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a7520 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0188.g7520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7521 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0188.g7521 ⟨trivial, trivial, trivial, a7520, trivial⟩

theorem a7522 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7522 ⟨trivial, a7521, trivial⟩

theorem a7523 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0188.g7523 ⟨trivial, a7522, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7524 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0188.g7524 ⟨a7523, a7519, trivial, trivial, trivial, trivial, trivial⟩

theorem a7525 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0188.g7525 ⟨a7524, trivial, trivial⟩

theorem a7526 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0188.g7526 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7527 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0188.g7527 ⟨a7526, trivial, trivial, trivial, trivial⟩

theorem a7528 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0188.g7528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7529 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0188.g7529 ⟨a7528, a7527, trivial⟩

theorem a7530 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0188.g7530 ⟨trivial, trivial, trivial, trivial⟩

theorem a7531 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0188.g7531 ⟨trivial, trivial, trivial, trivial, a7530, trivial⟩

theorem a7532 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0188.g7532 ⟨a7531, trivial, a7529, trivial⟩

theorem a7533 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7533 ⟨trivial, a7532, trivial⟩

theorem a7534 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0188.g7534 ⟨trivial, trivial, trivial, trivial⟩

theorem a7535 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0188.g7535 ⟨trivial, trivial, trivial, a7534, trivial⟩

theorem a7536 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7536 ⟨trivial, a7535, trivial⟩

theorem a7537 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0188.g7537 ⟨trivial, a7536, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7538 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0188.g7538 ⟨a7537, a7533, trivial, trivial⟩

theorem a7539 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0188.g7539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7540 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7540 ⟨trivial, a7539, trivial⟩

theorem a7541 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0188.g7541 ⟨trivial, a7540, trivial, trivial, trivial⟩

theorem a7542 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7542 ⟨trivial, a7541, trivial⟩

theorem a7543 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7543 ⟨trivial, a7542, trivial⟩

theorem a7544 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0188.g7544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7545 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0188.g7545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7546 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0188.g7546 ⟨a7545, trivial, a7544, trivial⟩

theorem a7547 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0188.g7547 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7548 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0188.g7548 ⟨trivial, trivial, trivial, trivial, trivial, a7547, trivial⟩

theorem a7549 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0188.g7549 ⟨a7548, trivial, trivial, a7546, trivial⟩

theorem a7550 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7550 ⟨trivial, a7549, trivial⟩

theorem a7551 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0188.g7551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7552 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0188.g7552 ⟨trivial, trivial, trivial, trivial, a7551, trivial⟩

theorem a7553 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7553 ⟨trivial, a7552, trivial⟩

theorem a7554 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0188.g7554 ⟨trivial, a7553, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7555 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0188.g7555 ⟨a7554, a7550, trivial, trivial, trivial⟩

theorem a7556 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7556 ⟨trivial, a7555, trivial⟩

theorem a7557 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0188.g7557 ⟨trivial, trivial, trivial, trivial⟩

theorem a7558 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0188.g7558 ⟨trivial, trivial, trivial, a7557, trivial⟩

theorem a7559 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0188.g7559 ⟨trivial, a7558, trivial⟩

theorem a7560 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0189.g7560 ⟨trivial, a7559, trivial, trivial, trivial⟩

theorem a7561 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0189.g7561 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7562 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0189.g7562 ⟨trivial, a7561, trivial⟩

theorem a7563 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0189.g7563 ⟨trivial, a7562, trivial, trivial, trivial, trivial⟩

theorem a7564 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0189.g7564 ⟨trivial, a7563, trivial⟩

theorem a7565 : GoodAt (mkPar 10 4) tab10 [4, 2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0189.g7565 ⟨trivial, a7564, trivial, trivial, a7560, trivial⟩

theorem a7566 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0189.g7566 ⟨a7565, a7556, a7543, trivial, a7538, trivial⟩

theorem a7567 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0189.g7567 ⟨a7566, trivial, a7525, trivial⟩

theorem a7568 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0189.g7568 ⟨a7567, a7510, trivial⟩

theorem a7569 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0189.g7569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7570 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0189.g7570 ⟨trivial, a7569, trivial⟩

theorem a7571 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0189.g7571 ⟨trivial, trivial, trivial, trivial, trivial, a7570, trivial⟩

theorem a7572 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0189.g7572 ⟨a7571, trivial, trivial, trivial⟩

theorem a7573 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0189.g7573 ⟨a7572, trivial⟩

theorem a7574 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0189.g7574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7575 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0189.g7575 ⟨a7574, trivial, trivial⟩

theorem a7576 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0189.g7576 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7577 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0189.g7577 ⟨a7576, a7575, a7573, trivial⟩

theorem a7578 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0189.g7578 ⟨trivial, trivial, trivial⟩

theorem a7579 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0189.g7579 ⟨trivial, trivial, trivial, trivial⟩

theorem a7580 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0189.g7580 ⟨trivial, a7579, trivial⟩

theorem a7581 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0189.g7581 ⟨trivial, a7580, trivial, trivial⟩

theorem a7582 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0189.g7582 ⟨trivial, trivial, trivial⟩

theorem a7583 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0189.g7583 ⟨trivial, a7582, trivial⟩

theorem a7584 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0189.g7584 ⟨trivial, trivial, trivial⟩

theorem a7585 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0189.g7585 ⟨trivial, trivial, trivial, trivial, trivial, a7584, trivial⟩

theorem a7586 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0189.g7586 ⟨a7585, a7583, trivial, trivial, trivial⟩

theorem a7587 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0189.g7587 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7588 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0189.g7588 ⟨trivial, trivial, trivial, trivial, trivial, a7587, trivial⟩

theorem a7589 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0189.g7589 ⟨a7588, a7586, trivial⟩

theorem a7590 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0189.g7590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7591 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0189.g7591 ⟨a7590, trivial, trivial, trivial⟩

theorem a7592 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0189.g7592 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7593 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0189.g7593 ⟨trivial, trivial, a7592, trivial⟩

theorem a7594 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0189.g7594 ⟨trivial, trivial, trivial, trivial, trivial, a7593, trivial⟩

theorem a7595 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0189.g7595 ⟨a7594, a7591, a7589, trivial⟩

theorem a7596 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0189.g7596 ⟨trivial, a7595, trivial⟩

theorem a7597 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0189.g7597 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7598 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0189.g7598 ⟨a7597, trivial⟩

theorem a7599 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0189.g7599 ⟨trivial, trivial, trivial, a7598, trivial⟩

theorem a7600 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0190.g7600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7601 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7601 ⟨trivial, a7600, trivial⟩

theorem a7602 : GoodAt (mkPar 10 4) tab10 [3, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0190.g7602 ⟨trivial, a7601, trivial, trivial⟩

theorem a7603 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0190.g7603 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7604 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0190.g7604 ⟨trivial, trivial, a7603, trivial⟩

theorem a7605 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0190.g7605 ⟨trivial, trivial, trivial, trivial⟩

theorem a7606 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7606 ⟨trivial, a7605, trivial⟩

theorem a7607 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0190.g7607 ⟨trivial, a7606, trivial, a7604, trivial⟩

theorem a7608 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7608 ⟨trivial, a7607, trivial⟩

theorem a7609 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0190.g7609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7610 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0190.g7610 ⟨a7609, a7608, trivial, a7602, trivial, trivial, a7599, trivial⟩

theorem a7611 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0190.g7611 ⟨a7610, a7596, a7581, a7578, trivial, a7577, trivial⟩

theorem a7612 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0190.g7612 ⟨a7611, trivial, trivial⟩

theorem a7613 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0190.g7613 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7614 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0190.g7614 ⟨a7613, trivial, trivial, trivial, trivial⟩

theorem a7615 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7615 ⟨trivial, a7614, trivial⟩

theorem a7616 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0190.g7616 ⟨trivial, trivial, a7615, trivial⟩

theorem a7617 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7617 ⟨trivial, a7616, trivial⟩

theorem a7618 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0190.g7618 ⟨trivial, trivial, trivial, trivial⟩

theorem a7619 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0190.g7619 ⟨trivial, trivial, trivial, a7618, trivial⟩

theorem a7620 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7620 ⟨trivial, a7619, trivial⟩

theorem a7621 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0190.g7621 ⟨trivial, a7620, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7622 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0190.g7622 ⟨a7621, a7617, trivial, trivial, trivial, trivial, trivial⟩

theorem a7623 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0190.g7623 ⟨a7622, trivial, trivial⟩

theorem a7624 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7624 ⟨trivial, a7623, trivial⟩

theorem a7625 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0190.g7625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7626 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0190.g7626 ⟨a7625, trivial, trivial, trivial⟩

theorem a7627 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0190.g7627 ⟨a7626, trivial⟩

theorem a7628 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0190.g7628 ⟨trivial, trivial, a7627, trivial⟩

theorem a7629 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7629 ⟨trivial, a7628, trivial⟩

theorem a7630 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0190.g7630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7631 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7631 ⟨trivial, a7630, trivial⟩

theorem a7632 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0190.g7632 ⟨trivial, a7631, trivial, trivial, trivial, trivial, trivial⟩

theorem a7633 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0190.g7633 ⟨a7632, a7629, trivial, trivial⟩

theorem a7634 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0190.g7634 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7635 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0190.g7635 ⟨a7634, trivial, trivial, trivial⟩

theorem a7636 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7636 ⟨trivial, a7635, trivial⟩

theorem a7637 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0190.g7637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7638 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0190.g7638 ⟨a7637, trivial, a7636, trivial⟩

theorem a7639 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0190.g7639 ⟨trivial, a7638, trivial⟩

theorem a7640 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0191.g7640 ⟨trivial, trivial, trivial, trivial⟩

theorem a7641 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0191.g7641 ⟨trivial, trivial, trivial, a7640, trivial⟩

theorem a7642 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7642 ⟨trivial, a7641, trivial⟩

theorem a7643 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0191.g7643 ⟨trivial, a7642, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7644 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0191.g7644 ⟨a7643, a7639, trivial, trivial⟩

theorem a7645 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7645 ⟨trivial, a7644, trivial⟩

theorem a7646 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0191.g7646 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7647 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7647 ⟨trivial, a7646, trivial⟩

theorem a7648 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0191.g7648 ⟨trivial, a7647, trivial, trivial, trivial⟩

theorem a7649 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7649 ⟨trivial, a7648, trivial⟩

theorem a7650 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0191.g7650 ⟨trivial, a7649, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7651 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0191.g7651 ⟨a7650, a7645, trivial, trivial, trivial, a7633, trivial⟩

theorem a7652 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0191.g7652 ⟨a7651, a7624, a7612, trivial⟩

theorem a7653 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0191.g7653 ⟨trivial, trivial, trivial⟩

theorem a7654 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0191.g7654 ⟨trivial, trivial, trivial, trivial, a7653, trivial⟩

theorem a7655 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0191.g7655 ⟨a7654, trivial, trivial, trivial⟩

theorem a7656 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0191.g7656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7657 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0191.g7657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7658 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0191.g7658 ⟨a7657, trivial, trivial, trivial, a7656, trivial⟩

theorem a7659 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0191.g7659 ⟨a7658, a7655, trivial⟩

theorem a7660 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0191.g7660 ⟨trivial, trivial, trivial⟩

theorem a7661 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7661 ⟨trivial, a7660, trivial⟩

theorem a7662 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7662 ⟨trivial, a7661, trivial⟩

theorem a7663 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0191.g7663 ⟨trivial, trivial, trivial, trivial, a7662, trivial⟩

theorem a7664 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0191.g7664 ⟨a7663, trivial, trivial⟩

theorem a7665 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0191.g7665 ⟨trivial, trivial, trivial⟩

theorem a7666 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0191.g7666 ⟨trivial, trivial, trivial⟩

theorem a7667 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7667 ⟨trivial, a7666, trivial⟩

theorem a7668 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0191.g7668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7669 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0191.g7669 ⟨a7668, a7667, trivial, trivial, a7665, trivial⟩

theorem a7670 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0191.g7670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7671 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7671 ⟨trivial, a7670, trivial⟩

theorem a7672 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0191.g7672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7673 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0191.g7673 ⟨a7672, a7671, a7669, trivial⟩

theorem a7674 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0191.g7674 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7675 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7675 ⟨trivial, a7674, trivial⟩

theorem a7676 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0191.g7676 ⟨trivial, a7675, trivial⟩

theorem a7677 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0191.g7677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7678 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0191.g7678 ⟨trivial, trivial, trivial, a7677, trivial⟩

theorem a7679 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0191.g7679 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
