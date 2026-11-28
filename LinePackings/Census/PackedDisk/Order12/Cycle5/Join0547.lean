module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2188
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2189
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2190
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2191
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0546

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a87520 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2188.g87520 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87521 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2188.g87521 ⟨a87520, trivial⟩

theorem a87522 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2188.g87522 ⟨trivial, a87521, trivial, trivial⟩

theorem a87523 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2188.g87523 ⟨trivial, trivial, trivial, a87522, trivial⟩

theorem a87524 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2188.g87524 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87525 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2188.g87525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87526 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2188.g87526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87527 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2188.g87527 ⟨a87526, trivial, a87525, a87524, trivial⟩

theorem a87528 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87528 ⟨trivial, a87527, trivial⟩

theorem a87529 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2188.g87529 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87530 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2188.g87530 ⟨a87529, trivial⟩

theorem a87531 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2188.g87531 ⟨a87530, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2188.g87532 ⟨a87531, a87528, a87523, trivial, trivial, trivial⟩

theorem a87533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2188.g87533 ⟨a87532, trivial, trivial⟩

theorem a87534 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87534 ⟨trivial, a87533, trivial⟩

theorem a87535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2188.g87535 ⟨trivial, trivial, trivial, trivial⟩

theorem a87536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2188.g87536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87537 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87537 ⟨trivial, a87536, trivial⟩

theorem a87538 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2188.g87538 ⟨trivial, a87537, trivial, trivial⟩

theorem a87539 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87539 ⟨trivial, a87538, trivial⟩

theorem a87540 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87540 ⟨trivial, a87539, trivial⟩

theorem a87541 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2188.g87541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87542 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2188.g87542 ⟨a87541, a87540, trivial, trivial, a87535, trivial⟩

theorem a87543 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2188.g87543 ⟨a87542, a87534, trivial⟩

theorem a87544 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87544 ⟨trivial, a87543, trivial⟩

theorem a87545 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2188.g87545 ⟨trivial, trivial, trivial, trivial⟩

theorem a87546 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2188.g87546 ⟨trivial, trivial, trivial, a87545, trivial⟩

theorem a87547 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2188.g87547 ⟨trivial, trivial, trivial, trivial⟩

theorem a87548 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 5, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2188.g87548 ⟨trivial, trivial, trivial, trivial⟩

theorem a87549 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87549 ⟨trivial, a87548, trivial⟩

theorem a87550 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2188.g87550 ⟨trivial, a87549, trivial, a87547, trivial⟩

theorem a87551 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2188.g87551 ⟨trivial, trivial, trivial, trivial⟩

theorem a87552 : GoodAt (mkPar 12 5) tab12 [3, 5, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87552 ⟨trivial, a87551, trivial⟩

theorem a87553 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2188.g87553 ⟨trivial, a87552, trivial, a87550, trivial, trivial⟩

theorem a87554 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2188.g87554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87555 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 8, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2188.g87555 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87556 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2188.g87556 ⟨a87555, trivial, trivial⟩

theorem a87557 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87557 ⟨trivial, a87556, trivial⟩

theorem a87558 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2188.g87558 ⟨trivial, trivial, trivial⟩

theorem a87559 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2188.g87559 ⟨trivial, a87558, trivial⟩

theorem a87560 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2189.g87560 ⟨trivial, a87559, a87557, trivial⟩

theorem a87561 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2189.g87561 ⟨trivial, a87560, trivial⟩

theorem a87562 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2189.g87562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87563 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block2189.g87563 ⟨a87562, a87561, trivial, a87554, a87553, trivial, trivial, trivial, trivial, a87546, trivial⟩

theorem a87564 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2189.g87564 ⟨a87563, a87544, a87519, a87507, trivial, trivial, a87503, trivial⟩

theorem a87565 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2189.g87565 ⟨a87564, a87490, trivial⟩

theorem a87566 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2189.g87566 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87567 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2189.g87567 ⟨a87566, trivial, trivial⟩

theorem a87568 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2189.g87568 ⟨trivial, trivial, trivial⟩

theorem a87569 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2189.g87569 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87570 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2189.g87570 ⟨a87569, a87568, trivial⟩

theorem a87571 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2189.g87571 ⟨trivial, trivial, a87570, trivial⟩

theorem a87572 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2189.g87572 ⟨trivial, trivial, trivial⟩

theorem a87573 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2189.g87573 ⟨trivial, trivial, trivial⟩

theorem a87574 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2189.g87574 ⟨trivial, a87573, trivial, trivial, trivial, trivial⟩

theorem a87575 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2189.g87575 ⟨a87574, a87572, trivial⟩

theorem a87576 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2189.g87576 ⟨trivial, a87575, trivial⟩

theorem a87577 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2189.g87577 ⟨trivial, a87576, a87571, a87567, trivial⟩

theorem a87578 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2189.g87578 ⟨trivial, trivial, trivial, trivial⟩

theorem a87579 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2189.g87579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87580 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2189.g87580 ⟨trivial, a87579, trivial⟩

theorem a87581 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2189.g87581 ⟨a87580, trivial⟩

theorem a87582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2189.g87582 ⟨trivial, a87581, trivial, trivial, trivial⟩

theorem a87583 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2189.g87583 ⟨a87582, a87578, trivial⟩

theorem a87584 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2189.g87584 ⟨a87583, trivial⟩

theorem a87585 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2189.g87585 ⟨trivial, a87584, trivial⟩

theorem a87586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2189.g87586 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87587 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2189.g87587 ⟨a87586, a87585, trivial⟩

theorem a87588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2189.g87588 ⟨trivial, trivial, trivial, trivial⟩

theorem a87589 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2189.g87589 ⟨a87588, trivial⟩

theorem a87590 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2189.g87590 ⟨trivial, a87589, trivial⟩

theorem a87591 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2189.g87591 ⟨trivial, a87590, trivial⟩

theorem a87592 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2189.g87592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2189.g87593 ⟨a87592, a87591, trivial, trivial⟩

theorem a87594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2189.g87594 ⟨a87593, trivial, trivial⟩

theorem a87595 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2189.g87595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87596 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2189.g87596 ⟨a87595, a87594, trivial⟩

theorem a87597 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2189.g87597 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2189.g87598 ⟨a87597, a87596, trivial⟩

theorem a87599 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2189.g87599 ⟨trivial, a87598, trivial⟩

theorem a87600 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2190.g87600 ⟨trivial, trivial, trivial, trivial⟩

theorem a87601 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2190.g87601 ⟨trivial, trivial, trivial⟩

theorem a87602 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2190.g87602 ⟨trivial, trivial, a87601, trivial⟩

theorem a87603 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2190.g87603 ⟨trivial, a87602, trivial⟩

theorem a87604 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2190.g87604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87605 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2190.g87605 ⟨a87604, a87603, trivial, trivial, trivial, a87600, trivial⟩

theorem a87606 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2190.g87606 ⟨a87605, a87599, a87587, trivial⟩

theorem a87607 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2190.g87607 ⟨trivial, trivial, trivial, trivial⟩

theorem a87608 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2190.g87608 ⟨trivial, a87607, trivial⟩

theorem a87609 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2190.g87609 ⟨a87608, trivial⟩

theorem a87610 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2190.g87610 ⟨trivial, trivial, trivial, trivial⟩

theorem a87611 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2190.g87611 ⟨trivial, trivial, trivial, trivial⟩

theorem a87612 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2190.g87612 ⟨trivial, a87611, trivial⟩

theorem a87613 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2190.g87613 ⟨trivial, a87612, a87610, trivial⟩

theorem a87614 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2190.g87614 ⟨a87613, a87609, a87606, trivial⟩

theorem a87615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2190.g87615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87616 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2190.g87616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87617 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2190.g87617 ⟨a87616, trivial, trivial, trivial, trivial⟩

theorem a87618 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2190.g87618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87619 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2190.g87619 ⟨a87618, a87617, trivial⟩

theorem a87620 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2190.g87620 ⟨a87619, trivial⟩

theorem a87621 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2190.g87621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2190.g87622 ⟨a87621, trivial, trivial, trivial, trivial⟩

theorem a87623 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2190.g87623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87624 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2190.g87624 ⟨a87623, a87622, trivial⟩

theorem a87625 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2190.g87625 ⟨a87624, trivial⟩

theorem a87626 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2190.g87626 ⟨trivial, a87625, a87620, trivial⟩

theorem a87627 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2190.g87627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87628 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2190.g87628 ⟨trivial, trivial, trivial, trivial, a87627, trivial⟩

theorem a87629 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2190.g87629 ⟨trivial, a87628, trivial⟩

theorem a87630 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2190.g87630 ⟨trivial, a87629, trivial, trivial, trivial, trivial⟩

theorem a87631 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2190.g87631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87632 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2190.g87632 ⟨a87631, trivial, a87630, trivial⟩

theorem a87633 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2190.g87633 ⟨a87632, trivial⟩

theorem a87634 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2190.g87634 ⟨trivial, a87633, trivial, trivial, trivial, trivial⟩

theorem a87635 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2190.g87635 ⟨a87634, a87626, a87615, trivial⟩

theorem a87636 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2190.g87636 ⟨a87635, trivial⟩

theorem a87637 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2190.g87637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87638 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2190.g87638 ⟨a87637, trivial⟩

theorem a87639 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2190.g87639 ⟨trivial, a87638, trivial, trivial, trivial⟩

theorem a87640 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2191.g87640 ⟨trivial, trivial, trivial, trivial⟩

theorem a87641 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2191.g87641 ⟨trivial, a87640, trivial⟩

theorem a87642 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2191.g87642 ⟨trivial, a87641, trivial, trivial⟩

theorem a87643 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2191.g87643 ⟨trivial, a87642, trivial⟩

theorem a87644 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 39 Block2191.g87644 ⟨trivial, a87643, a87639, trivial, trivial, trivial, trivial⟩

theorem a87645 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2191.g87645 ⟨a87644, trivial, trivial⟩

theorem a87646 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2191.g87646 ⟨a87645, a87636, trivial⟩

theorem a87647 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2191.g87647 ⟨trivial, trivial, trivial, trivial⟩

theorem a87648 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2191.g87648 ⟨trivial, a87647, trivial, trivial, trivial, trivial, trivial⟩

theorem a87649 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2191.g87649 ⟨a87648, trivial, trivial⟩

theorem a87650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2191.g87650 ⟨trivial, a87649, trivial⟩

theorem a87651 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2191.g87651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87652 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2191.g87652 ⟨a87651, trivial, trivial⟩

theorem a87653 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2191.g87653 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87654 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2191.g87654 ⟨a87653, a87652, trivial⟩

theorem a87655 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2191.g87655 ⟨trivial, a87654, trivial⟩

theorem a87656 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2191.g87656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87657 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2191.g87657 ⟨trivial, trivial, trivial, trivial⟩

theorem a87658 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2191.g87658 ⟨trivial, trivial, trivial⟩

theorem a87659 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2191.g87659 ⟨trivial, a87658, a87657, trivial⟩

theorem a87660 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2191.g87660 ⟨trivial, a87659, trivial⟩

theorem a87661 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2191.g87661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87662 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 23 Block2191.g87662 ⟨a87661, a87660, trivial, a87656, trivial, trivial, trivial, trivial⟩

theorem a87663 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2191.g87663 ⟨a87662, a87655, trivial, trivial, a87650, trivial⟩

theorem a87664 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2191.g87664 ⟨a87663, a87646, trivial⟩

theorem a87665 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2191.g87665 ⟨trivial, trivial, trivial, trivial⟩

theorem a87666 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2191.g87666 ⟨a87665, trivial⟩

theorem a87667 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2191.g87667 ⟨trivial, a87666, trivial, trivial⟩

theorem a87668 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2191.g87668 ⟨trivial, trivial, trivial, trivial⟩

theorem a87669 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2191.g87669 ⟨a87668, trivial⟩

theorem a87670 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2191.g87670 ⟨trivial, a87669, trivial⟩

theorem a87671 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2191.g87671 ⟨trivial, a87670, a87667, trivial⟩

theorem a87672 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2191.g87672 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87673 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2191.g87673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87674 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2191.g87674 ⟨a87673, trivial, trivial, trivial, trivial⟩

theorem a87675 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2191.g87675 ⟨trivial, a87674, trivial⟩

theorem a87676 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2191.g87676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87677 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2191.g87677 ⟨trivial, trivial, trivial⟩

theorem a87678 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2191.g87678 ⟨trivial, a87677, trivial, trivial, trivial, trivial, a87676, trivial⟩

theorem a87679 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2191.g87679 ⟨a87678, a87675, trivial, a87672, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
