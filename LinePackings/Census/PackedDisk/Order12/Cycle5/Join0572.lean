module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2288
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2289
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2290
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2291
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0571

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a91520 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2288.g91520 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91521 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2288.g91521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91522 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2288.g91522 ⟨trivial, a91521, trivial⟩

theorem a91523 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2288.g91523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91524 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2288.g91524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a91523, trivial⟩

theorem a91525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2288.g91525 ⟨a91524, a91522, a91520, trivial⟩

theorem a91526 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2288.g91526 ⟨trivial, trivial, trivial, trivial⟩

theorem a91527 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2288.g91527 ⟨trivial, a91526, trivial⟩

theorem a91528 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2288.g91528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91529 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2288.g91529 ⟨trivial, trivial, trivial, trivial, trivial, a91528, trivial⟩

theorem a91530 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2288.g91530 ⟨a91529, a91527, trivial, trivial, a91525, trivial⟩

theorem a91531 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2288.g91531 ⟨a91530, a91519, trivial⟩

theorem a91532 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2288.g91532 ⟨trivial, trivial, trivial⟩

theorem a91533 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2288.g91533 ⟨trivial, a91532, trivial⟩

theorem a91534 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2288.g91534 ⟨a91533, a91531, trivial⟩

theorem a91535 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2288.g91535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91536 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2288.g91536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2288.g91537 ⟨a91536, trivial, trivial, trivial, a91535, trivial⟩

theorem a91538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2288.g91538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91539 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2288.g91539 ⟨trivial, trivial, trivial, trivial, trivial, a91538, trivial⟩

theorem a91540 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2288.g91540 ⟨a91539, a91537, trivial⟩

theorem a91541 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2288.g91541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91542 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2288.g91542 ⟨trivial, trivial, a91541, trivial⟩

theorem a91543 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2288.g91543 ⟨trivial, trivial, trivial, trivial⟩

theorem a91544 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2288.g91544 ⟨trivial, a91543, trivial⟩

theorem a91545 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2288.g91545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91546 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2288.g91546 ⟨a91545, a91544, trivial, trivial, trivial, trivial, a91542, trivial⟩

theorem a91547 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2288.g91547 ⟨a91546, trivial, a91540, trivial⟩

theorem a91548 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2288.g91548 ⟨trivial, trivial, trivial, trivial⟩

theorem a91549 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2288.g91549 ⟨trivial, trivial, a91548, trivial⟩

theorem a91550 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2288.g91550 ⟨trivial, trivial, trivial, trivial⟩

theorem a91551 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2288.g91551 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91552 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2288.g91552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91553 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2288.g91553 ⟨a91552, trivial, a91551, trivial⟩

theorem a91554 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2288.g91554 ⟨trivial, trivial, trivial, trivial⟩

theorem a91555 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2288.g91555 ⟨trivial, a91554, trivial⟩

theorem a91556 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2288.g91556 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91557 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2288.g91557 ⟨trivial, trivial, trivial, trivial, trivial, a91556, trivial⟩

theorem a91558 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2288.g91558 ⟨a91557, a91555, a91553, trivial⟩

theorem a91559 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2288.g91559 ⟨trivial, a91558, trivial⟩

theorem a91560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2289.g91560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91561 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2289.g91561 ⟨trivial, trivial, a91560, trivial⟩

theorem a91562 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2289.g91562 ⟨trivial, trivial, trivial, trivial⟩

theorem a91563 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91563 ⟨trivial, a91562, trivial⟩

theorem a91564 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2289.g91564 ⟨trivial, a91563, trivial, a91561, trivial⟩

theorem a91565 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2289.g91565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91566 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2289.g91566 ⟨trivial, trivial, trivial, a91565, trivial⟩

theorem a91567 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91567 ⟨trivial, a91566, trivial⟩

theorem a91568 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2289.g91568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91569 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2289.g91569 ⟨a91568, a91567, trivial, trivial, trivial, trivial, a91564, trivial⟩

theorem a91570 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2289.g91570 ⟨a91569, a91559, a91550, a91549, trivial, trivial, a91547, trivial⟩

theorem a91571 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2289.g91571 ⟨a91570, a91534, a91512, trivial, trivial⟩

theorem a91572 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2289.g91572 ⟨trivial, trivial, trivial⟩

theorem a91573 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91573 ⟨trivial, a91572, trivial⟩

theorem a91574 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2289.g91574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91575 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2289.g91575 ⟨a91574, a91573, trivial, trivial, trivial⟩

theorem a91576 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91576 ⟨trivial, a91575, trivial⟩

theorem a91577 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2289.g91577 ⟨a91576, a91571, trivial⟩

theorem a91578 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2289.g91578 ⟨trivial, trivial, trivial⟩

theorem a91579 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91579 ⟨trivial, a91578, trivial⟩

theorem a91580 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2289.g91580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91581 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2289.g91581 ⟨a91580, a91579, trivial, trivial, trivial⟩

theorem a91582 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2289.g91582 ⟨trivial, trivial, trivial⟩

theorem a91583 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91583 ⟨trivial, a91582, trivial⟩

theorem a91584 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2289.g91584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91585 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2289.g91585 ⟨a91584, a91583, trivial, trivial, trivial⟩

theorem a91586 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91586 ⟨trivial, a91585, trivial⟩

theorem a91587 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2289.g91587 ⟨trivial, trivial, trivial, trivial⟩

theorem a91588 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2289.g91588 ⟨a91587, a91586, a91581, trivial⟩

theorem a91589 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2289.g91589 ⟨a91588, a91577, trivial⟩

theorem a91590 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2289.g91590 ⟨trivial, trivial, trivial⟩

theorem a91591 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2289.g91591 ⟨trivial, trivial, trivial⟩

theorem a91592 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91592 ⟨trivial, a91591, trivial⟩

theorem a91593 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2289.g91593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91594 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2289.g91594 ⟨a91593, a91592, trivial, a91590, trivial⟩

theorem a91595 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2289.g91595 ⟨trivial, trivial, trivial⟩

theorem a91596 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91596 ⟨trivial, a91595, trivial⟩

theorem a91597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2289.g91597 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91598 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91598 ⟨trivial, a91597, trivial⟩

theorem a91599 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2289.g91599 ⟨trivial, a91598, trivial⟩

theorem a91600 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2290.g91600 ⟨trivial, a91599, trivial⟩

theorem a91601 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2290.g91601 ⟨trivial, trivial, trivial, trivial, a91600, trivial⟩

theorem a91602 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2290.g91602 ⟨a91601, a91596, a91594, trivial⟩

theorem a91603 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2290.g91603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91604 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2290.g91604 ⟨a91603, trivial, trivial, trivial, trivial, trivial⟩

theorem a91605 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2290.g91605 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91606 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2290.g91606 ⟨trivial, a91605, trivial⟩

theorem a91607 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2290.g91607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91608 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2290.g91608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a91607, trivial⟩

theorem a91609 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2290.g91609 ⟨a91608, a91606, trivial, trivial, a91604, trivial⟩

theorem a91610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2290.g91610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91611 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2290.g91611 ⟨trivial, trivial, trivial, trivial, trivial, a91610, trivial⟩

theorem a91612 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2290.g91612 ⟨a91611, a91609, trivial⟩

theorem a91613 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2290.g91613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91614 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2290.g91614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91615 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2290.g91615 ⟨trivial, a91614, trivial⟩

theorem a91616 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2290.g91616 ⟨trivial, a91615, a91613, trivial⟩

theorem a91617 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2290.g91617 ⟨trivial, trivial, trivial, trivial⟩

theorem a91618 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2290.g91618 ⟨trivial, a91617, trivial⟩

theorem a91619 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2290.g91619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91620 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2290.g91620 ⟨a91619, a91618, trivial, trivial, trivial, a91616, trivial⟩

theorem a91621 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2290.g91621 ⟨a91620, trivial, a91612, trivial⟩

theorem a91622 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2290.g91622 ⟨trivial, trivial, trivial, trivial⟩

theorem a91623 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2290.g91623 ⟨trivial, trivial, trivial, a91622, trivial⟩

theorem a91624 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2290.g91624 ⟨trivial, trivial, trivial⟩

theorem a91625 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2290.g91625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91626 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2290.g91626 ⟨a91625, a91624, a91623, trivial⟩

theorem a91627 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2290.g91627 ⟨trivial, trivial, trivial⟩

theorem a91628 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2290.g91628 ⟨trivial, trivial, trivial⟩

theorem a91629 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2290.g91629 ⟨trivial, a91628, trivial⟩

theorem a91630 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2290.g91630 ⟨trivial, a91629, trivial, a91627, trivial⟩

theorem a91631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2290.g91631 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2290.g91632 ⟨trivial, trivial, trivial, trivial, a91631, trivial⟩

theorem a91633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2290.g91633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2290.g91634 ⟨trivial, a91633, trivial⟩

theorem a91635 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2290.g91635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91636 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2290.g91636 ⟨a91635, a91634, a91632, trivial⟩

theorem a91637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2290.g91637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91638 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2290.g91638 ⟨trivial, trivial, trivial, trivial, a91637, trivial⟩

theorem a91639 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2290.g91639 ⟨a91638, a91636, trivial⟩

theorem a91640 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91640 ⟨trivial, a91639, trivial⟩

theorem a91641 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2291.g91641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2291.g91642 ⟨trivial, trivial, trivial, trivial, trivial, a91641, trivial⟩

theorem a91643 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2291.g91643 ⟨trivial, trivial, a91642, trivial⟩

theorem a91644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2291.g91644 ⟨trivial, trivial, trivial, trivial⟩

theorem a91645 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91645 ⟨trivial, a91644, trivial⟩

theorem a91646 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2291.g91646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91647 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2291.g91647 ⟨a91646, a91645, trivial, a91643, trivial⟩

theorem a91648 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2291.g91648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91649 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2291.g91649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91650 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2291.g91650 ⟨trivial, trivial, trivial, a91649, trivial⟩

theorem a91651 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2291.g91651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91652 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91652 ⟨trivial, a91651, trivial⟩

theorem a91653 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2291.g91653 ⟨trivial, a91652, a91650, trivial⟩

theorem a91654 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91654 ⟨trivial, a91653, trivial⟩

theorem a91655 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2291.g91655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91656 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2291.g91656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a91655, trivial⟩

theorem a91657 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2291.g91657 ⟨a91656, a91654, trivial, a91648, trivial, trivial, trivial, a91647, trivial⟩

theorem a91658 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2291.g91658 ⟨a91657, a91640, a91630, a91626, trivial, trivial, a91621, trivial⟩

theorem a91659 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2291.g91659 ⟨a91658, a91602, trivial, trivial⟩

theorem a91660 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2291.g91660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91661 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2291.g91661 ⟨a91660, trivial, trivial, trivial⟩

theorem a91662 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91662 ⟨trivial, a91661, trivial⟩

theorem a91663 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2291.g91663 ⟨a91662, a91659, trivial⟩

theorem a91664 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2291.g91664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91665 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91665 ⟨trivial, a91664, trivial⟩

theorem a91666 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91666 ⟨trivial, a91665, trivial⟩

theorem a91667 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91667 ⟨trivial, a91666, trivial⟩

theorem a91668 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2291.g91668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2291.g91669 ⟨a91668, trivial, trivial, trivial, a91667, trivial⟩

theorem a91670 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2291.g91670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91671 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91671 ⟨trivial, a91670, trivial⟩

theorem a91672 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91672 ⟨trivial, a91671, trivial⟩

theorem a91673 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91673 ⟨trivial, a91672, trivial⟩

theorem a91674 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91674 ⟨trivial, a91673, trivial⟩

theorem a91675 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2291.g91675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91676 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91676 ⟨trivial, a91675, trivial⟩

theorem a91677 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91677 ⟨trivial, a91676, trivial⟩

theorem a91678 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2291.g91678 ⟨trivial, a91677, trivial⟩

theorem a91679 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2291.g91679 ⟨trivial, trivial, trivial, trivial, trivial, a91678, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
