module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0988
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0989
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0990
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0991
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0246

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a39520 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0988.g39520 ⟨a39519, trivial, trivial⟩

theorem a39521 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0988.g39521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39522 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0988.g39522 ⟨a39521, trivial, trivial, trivial, trivial⟩

theorem a39523 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0988.g39523 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39524 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0988.g39524 ⟨trivial, trivial, trivial, trivial, trivial, a39523, trivial⟩

theorem a39525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0988.g39525 ⟨a39524, a39522, trivial⟩

theorem a39526 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39526 ⟨trivial, a39525, trivial⟩

theorem a39527 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0988.g39527 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39528 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0988.g39528 ⟨trivial, trivial, a39527, trivial⟩

theorem a39529 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0988.g39529 ⟨trivial, trivial, trivial, trivial⟩

theorem a39530 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0988.g39530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39531 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0988.g39531 ⟨trivial, trivial, a39530, trivial⟩

theorem a39532 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39532 ⟨trivial, a39531, trivial⟩

theorem a39533 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0988.g39533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39534 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0988.g39534 ⟨a39533, a39532, a39529, trivial, trivial, trivial, a39528, trivial⟩

theorem a39535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0988.g39535 ⟨a39534, a39526, trivial, trivial⟩

theorem a39536 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0988.g39536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39537 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0988.g39537 ⟨a39536, trivial, trivial, trivial, trivial⟩

theorem a39538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0988.g39538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39539 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0988.g39539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a39538, trivial⟩

theorem a39540 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0988.g39540 ⟨a39539, a39537, trivial⟩

theorem a39541 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39541 ⟨trivial, a39540, trivial⟩

theorem a39542 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0988.g39542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39543 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0988.g39543 ⟨trivial, trivial, a39542, trivial⟩

theorem a39544 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39544 ⟨trivial, a39543, trivial⟩

theorem a39545 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0988.g39545 ⟨trivial, a39544, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39546 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0988.g39546 ⟨a39545, a39541, trivial, trivial⟩

theorem a39547 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39547 ⟨trivial, a39546, trivial⟩

theorem a39548 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39548 ⟨trivial, a39547, trivial⟩

theorem a39549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0988.g39549 ⟨trivial, trivial, trivial, trivial⟩

theorem a39550 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0988.g39550 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39551 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39551 ⟨trivial, a39550, trivial⟩

theorem a39552 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39552 ⟨trivial, a39551, trivial⟩

theorem a39553 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0988.g39553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39554 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0988.g39554 ⟨a39553, a39552, trivial, trivial, trivial, trivial, a39549, trivial⟩

theorem a39555 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0988.g39555 ⟨a39554, trivial, trivial⟩

theorem a39556 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39556 ⟨trivial, a39555, trivial⟩

theorem a39557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0988.g39557 ⟨trivial, trivial, trivial, trivial⟩

theorem a39558 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0988.g39558 ⟨trivial, a39557, trivial⟩

theorem a39559 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0988.g39559 ⟨trivial, a39558, trivial, trivial, trivial⟩

theorem a39560 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0989.g39560 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39561 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0989.g39561 ⟨trivial, trivial, a39560, trivial⟩

theorem a39562 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0989.g39562 ⟨trivial, a39561, trivial⟩

theorem a39563 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0989.g39563 ⟨trivial, a39562, trivial, trivial, trivial⟩

theorem a39564 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0989.g39564 ⟨trivial, a39563, trivial⟩

theorem a39565 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0989.g39565 ⟨trivial, a39564, trivial⟩

theorem a39566 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0989.g39566 ⟨trivial, trivial, trivial⟩

theorem a39567 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0989.g39567 ⟨trivial, a39566, trivial⟩

theorem a39568 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0989.g39568 ⟨trivial, a39567, trivial, trivial⟩

theorem a39569 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0989.g39569 ⟨trivial, a39568, trivial⟩

theorem a39570 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block0989.g39570 ⟨trivial, a39569, a39565, trivial, trivial, trivial, trivial, a39559, trivial⟩

theorem a39571 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0989.g39571 ⟨a39570, a39556, a39548, trivial, trivial, a39535, trivial⟩

theorem a39572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0989.g39572 ⟨a39571, a39520, trivial⟩

theorem a39573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0989.g39573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39574 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0989.g39574 ⟨a39573, trivial, trivial⟩

theorem a39575 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0989.g39575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39576 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0989.g39576 ⟨a39575, a39574, trivial⟩

theorem a39577 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0989.g39577 ⟨trivial, a39576, trivial⟩

theorem a39578 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0989.g39578 ⟨a39577, a39572, trivial⟩

theorem a39579 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0989.g39579 ⟨trivial, trivial, trivial, trivial⟩

theorem a39580 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0989.g39580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39581 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0989.g39581 ⟨trivial, trivial, a39580, trivial⟩

theorem a39582 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0989.g39582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39583 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block0989.g39583 ⟨a39582, a39581, a39579, trivial, trivial, trivial, trivial⟩

theorem a39584 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0989.g39584 ⟨a39583, trivial, trivial⟩

theorem a39585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0989.g39585 ⟨trivial, trivial, trivial, trivial⟩

theorem a39586 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0989.g39586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39587 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 118 Block0989.g39587 ⟨trivial, trivial, trivial, a39586, trivial, trivial, a39585, trivial⟩

theorem a39588 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0989.g39588 ⟨a39587, a39584, trivial⟩

theorem a39589 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0989.g39589 ⟨trivial, trivial, trivial, trivial⟩

theorem a39590 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0989.g39590 ⟨trivial, trivial, trivial, trivial⟩

theorem a39591 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0989.g39591 ⟨a39590, trivial, a39589, trivial⟩

theorem a39592 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0989.g39592 ⟨trivial, trivial, trivial⟩

theorem a39593 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0989.g39593 ⟨trivial, trivial, trivial, trivial⟩

theorem a39594 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0989.g39594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39595 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0989.g39595 ⟨trivial, a39594, trivial⟩

theorem a39596 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0989.g39596 ⟨trivial, a39595, trivial⟩

theorem a39597 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0989.g39597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39598 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0989.g39598 ⟨a39597, a39596, a39593, trivial, trivial, trivial, a39592, trivial⟩

theorem a39599 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0989.g39599 ⟨a39598, trivial, trivial⟩

theorem a39600 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0990.g39600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39601 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0990.g39601 ⟨trivial, trivial, a39600, trivial⟩

theorem a39602 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0990.g39602 ⟨trivial, trivial, trivial, trivial⟩

theorem a39603 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0990.g39603 ⟨trivial, trivial, trivial⟩

theorem a39604 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39604 ⟨trivial, a39603, trivial⟩

theorem a39605 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0990.g39605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39606 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0990.g39606 ⟨a39605, a39604, a39602, trivial, trivial, trivial, a39601, trivial⟩

theorem a39607 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0990.g39607 ⟨a39606, trivial, trivial⟩

theorem a39608 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39608 ⟨trivial, a39607, trivial⟩

theorem a39609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0990.g39609 ⟨trivial, trivial, trivial⟩

theorem a39610 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39610 ⟨trivial, a39609, trivial⟩

theorem a39611 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0990.g39611 ⟨trivial, a39610, trivial, trivial⟩

theorem a39612 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0990.g39612 ⟨trivial, trivial, trivial⟩

theorem a39613 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39613 ⟨trivial, a39612, trivial⟩

theorem a39614 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0990.g39614 ⟨trivial, a39613, trivial, trivial⟩

theorem a39615 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39615 ⟨trivial, a39614, trivial⟩

theorem a39616 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0990.g39616 ⟨trivial, a39615, trivial, trivial, trivial, trivial, a39611, trivial⟩

theorem a39617 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0990.g39617 ⟨a39616, a39608, a39599, trivial⟩

theorem a39618 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39618 ⟨trivial, a39617, trivial⟩

theorem a39619 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0990.g39619 ⟨trivial, trivial, trivial, trivial⟩

theorem a39620 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0990.g39620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39621 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0990.g39621 ⟨trivial, trivial, trivial, trivial⟩

theorem a39622 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0990.g39622 ⟨trivial, trivial, trivial⟩

theorem a39623 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0990.g39623 ⟨trivial, a39622, trivial, trivial⟩

theorem a39624 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0990.g39624 ⟨trivial, trivial, trivial, trivial⟩

theorem a39625 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39625 ⟨trivial, a39624, trivial⟩

theorem a39626 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0990.g39626 ⟨trivial, a39625, trivial, a39623, trivial⟩

theorem a39627 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39627 ⟨trivial, a39626, trivial⟩

theorem a39628 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0990.g39628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39629 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0990.g39629 ⟨a39628, a39627, a39621, a39620, trivial, trivial, a39619, trivial⟩

theorem a39630 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0990.g39630 ⟨a39629, a39618, a39591, trivial, trivial, a39588, trivial⟩

theorem a39631 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0990.g39631 ⟨a39630, a39578, a39484, trivial⟩

theorem a39632 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0990.g39632 ⟨trivial, trivial, trivial⟩

theorem a39633 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39633 ⟨trivial, a39632, trivial⟩

theorem a39634 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0990.g39634 ⟨trivial, a39633, trivial⟩

theorem a39635 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0990.g39635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39636 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0990.g39636 ⟨a39635, a39634, trivial, trivial⟩

theorem a39637 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0990.g39637 ⟨a39636, trivial, trivial⟩

theorem a39638 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0990.g39638 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39639 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0990.g39639 ⟨a39638, a39637, trivial⟩

theorem a39640 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0991.g39640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39641 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0991.g39641 ⟨a39640, trivial, trivial, trivial, trivial, trivial⟩

theorem a39642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0991.g39642 ⟨a39641, a39639, trivial⟩

theorem a39643 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0991.g39643 ⟨trivial, trivial, trivial, trivial⟩

theorem a39644 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0991.g39644 ⟨a39643, trivial, a39642, trivial⟩

theorem a39645 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0991.g39645 ⟨trivial, trivial, trivial, trivial⟩

theorem a39646 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0991.g39646 ⟨trivial, trivial, a39645, trivial⟩

theorem a39647 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0991.g39647 ⟨trivial, trivial, trivial⟩

theorem a39648 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0991.g39648 ⟨trivial, a39647, trivial⟩

theorem a39649 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0991.g39649 ⟨trivial, a39648, a39646, trivial⟩

theorem a39650 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0991.g39650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39651 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0991.g39651 ⟨a39650, trivial, trivial⟩

theorem a39652 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0991.g39652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39653 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0991.g39653 ⟨a39652, trivial, trivial, trivial⟩

theorem a39654 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0991.g39654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39655 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0991.g39655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39656 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0991.g39656 ⟨trivial, a39655, trivial⟩

theorem a39657 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0991.g39657 ⟨trivial, a39656, trivial, trivial, trivial, trivial, a39654, trivial⟩

theorem a39658 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0991.g39658 ⟨a39657, a39653, trivial⟩

theorem a39659 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0991.g39659 ⟨trivial, a39658, trivial⟩

theorem a39660 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0991.g39660 ⟨trivial, a39659, a39651, trivial⟩

theorem a39661 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0991.g39661 ⟨trivial, trivial, trivial⟩

theorem a39662 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0991.g39662 ⟨trivial, trivial, trivial, trivial⟩

theorem a39663 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0991.g39663 ⟨trivial, trivial, trivial⟩

theorem a39664 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0991.g39664 ⟨trivial, a39663, trivial, trivial⟩

theorem a39665 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0991.g39665 ⟨a39664, trivial⟩

theorem a39666 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0991.g39666 ⟨trivial, a39665, trivial, trivial⟩

theorem a39667 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 102 Block0991.g39667 ⟨trivial, trivial, a39666, a39662, trivial, trivial, a39661, trivial⟩

theorem a39668 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0991.g39668 ⟨a39667, a39660, a39649, trivial, trivial⟩

theorem a39669 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0991.g39669 ⟨a39668, trivial, trivial⟩

theorem a39670 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0991.g39670 ⟨trivial, trivial, trivial⟩

theorem a39671 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0991.g39671 ⟨trivial, a39670, trivial⟩

theorem a39672 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0991.g39672 ⟨trivial, a39671, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0991.g39673 ⟨a39672, trivial, trivial⟩

theorem a39674 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0991.g39674 ⟨trivial, trivial, trivial⟩

theorem a39675 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0991.g39675 ⟨trivial, a39674, trivial⟩

theorem a39676 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0991.g39676 ⟨trivial, a39675, trivial, trivial⟩

theorem a39677 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0991.g39677 ⟨trivial, trivial, trivial, trivial⟩

theorem a39678 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0991.g39678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39679 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0991.g39679 ⟨a39678, a39677, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
