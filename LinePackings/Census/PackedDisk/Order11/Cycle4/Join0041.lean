module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0164
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0165
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0166
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0167
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0040

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a6560 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0164.g6560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6561 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0164.g6561 ⟨a6560, a6559, trivial, trivial⟩

theorem a6562 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0164.g6562 ⟨trivial, a6561, trivial⟩

theorem a6563 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0164.g6563 ⟨trivial, a6562, trivial, trivial⟩

theorem a6564 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0164.g6564 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6565 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0164.g6565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6566 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0164.g6566 ⟨a6565, trivial, a6564, trivial⟩

theorem a6567 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0164.g6567 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6568 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0164.g6568 ⟨trivial, trivial, a6567, trivial⟩

theorem a6569 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0164.g6569 ⟨trivial, a6568, trivial⟩

theorem a6570 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0164.g6570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6571 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0164.g6571 ⟨a6570, a6569, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6572 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0164.g6572 ⟨a6571, trivial, a6566, trivial, trivial⟩

theorem a6573 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0164.g6573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6574 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0164.g6574 ⟨a6573, trivial, trivial, trivial, trivial⟩

theorem a6575 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0164.g6575 ⟨trivial, a6574, trivial⟩

theorem a6576 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0164.g6576 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6577 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0164.g6577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6578 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0164.g6578 ⟨a6577, trivial, a6576, trivial, trivial⟩

theorem a6579 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0164.g6579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6580 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0164.g6580 ⟨trivial, a6579, trivial⟩

theorem a6581 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0164.g6581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6582 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0164.g6582 ⟨a6581, a6580, trivial, trivial, trivial, trivial, a6578, trivial⟩

theorem a6583 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0164.g6583 ⟨a6582, a6575, a6572, trivial⟩

theorem a6584 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0164.g6584 ⟨trivial, a6583, trivial⟩

theorem a6585 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0164.g6585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6586 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0164.g6586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6587 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0164.g6587 ⟨trivial, a6586, trivial⟩

theorem a6588 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0164.g6588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6589 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0164.g6589 ⟨a6588, a6587, a6585, trivial⟩

theorem a6590 : GoodAt (mkPar 11 4) tab11 [1, 4, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0164.g6590 ⟨trivial, trivial, trivial⟩

theorem a6591 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0164.g6591 ⟨trivial, a6590, trivial, trivial⟩

theorem a6592 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0164.g6592 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6593 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0164.g6593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6594 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0164.g6594 ⟨trivial, a6593, trivial⟩

theorem a6595 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0164.g6595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6596 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0164.g6596 ⟨a6595, a6594, trivial, a6592, trivial⟩

theorem a6597 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0164.g6597 ⟨trivial, a6596, trivial⟩

theorem a6598 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0164.g6598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6599 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0164.g6599 ⟨a6598, a6597, trivial, a6591, trivial, trivial, trivial, a6589, trivial⟩

theorem a6600 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 18 Block0165.g6600 ⟨a6599, a6584, trivial, a6563, a6558, trivial, a6556, trivial⟩

theorem a6601 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0165.g6601 ⟨a6600, a6542, a6479, trivial, trivial⟩

theorem a6602 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0165.g6602 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6603 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0165.g6603 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6604 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0165.g6604 ⟨a6603, a6602, trivial⟩

theorem a6605 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0165.g6605 ⟨trivial, a6604, trivial⟩

theorem a6606 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0165.g6606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6607 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0165.g6607 ⟨a6606, a6605, trivial, trivial, trivial⟩

theorem a6608 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0165.g6608 ⟨trivial, a6607, trivial⟩

theorem a6609 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0165.g6609 ⟨a6608, a6601, trivial⟩

theorem a6610 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0165.g6610 ⟨trivial, trivial, trivial⟩

theorem a6611 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0165.g6611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6612 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0165.g6612 ⟨trivial, trivial, trivial, a6611, trivial⟩

theorem a6613 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0165.g6613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6614 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0165.g6614 ⟨a6613, trivial, a6612, trivial, trivial⟩

theorem a6615 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0165.g6615 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6616 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0165.g6616 ⟨a6615, a6614, trivial⟩

theorem a6617 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0165.g6617 ⟨trivial, a6616, trivial⟩

theorem a6618 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0165.g6618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6619 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0165.g6619 ⟨trivial, trivial, a6618, trivial, trivial⟩

theorem a6620 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0165.g6620 ⟨trivial, a6619, trivial⟩

theorem a6621 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0165.g6621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6622 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0165.g6622 ⟨trivial, trivial, a6621, trivial⟩

theorem a6623 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0165.g6623 ⟨trivial, a6622, trivial⟩

theorem a6624 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0165.g6624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6625 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0165.g6625 ⟨a6624, a6623, trivial, trivial, trivial, trivial, trivial, a6620, trivial⟩

theorem a6626 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0165.g6626 ⟨a6625, a6617, a6610, trivial, trivial⟩

theorem a6627 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0165.g6627 ⟨trivial, trivial, trivial⟩

theorem a6628 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0165.g6628 ⟨trivial, a6627, trivial, trivial⟩

theorem a6629 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0165.g6629 ⟨trivial, trivial, a6628, trivial⟩

theorem a6630 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0165.g6630 ⟨trivial, trivial, trivial⟩

theorem a6631 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0165.g6631 ⟨trivial, a6630, trivial, trivial⟩

theorem a6632 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0165.g6632 ⟨trivial, a6631, trivial⟩

theorem a6633 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0165.g6633 ⟨trivial, a6632, a6629, trivial⟩

theorem a6634 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0165.g6634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6635 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0165.g6635 ⟨a6634, trivial, trivial, trivial, trivial⟩

theorem a6636 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0165.g6636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6637 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0165.g6637 ⟨a6636, a6635, trivial⟩

theorem a6638 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0165.g6638 ⟨trivial, a6637, trivial⟩

theorem a6639 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0165.g6639 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6640 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0166.g6640 ⟨a6639, a6638, trivial, trivial, trivial⟩

theorem a6641 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0166.g6641 ⟨trivial, trivial, trivial, trivial⟩

theorem a6642 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0166.g6642 ⟨a6641, trivial, a6640, trivial⟩

theorem a6643 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0166.g6643 ⟨trivial, trivial, trivial, trivial⟩

theorem a6644 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0166.g6644 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6645 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0166.g6645 ⟨a6644, trivial, trivial⟩

theorem a6646 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0166.g6646 ⟨trivial, trivial, a6645, trivial⟩

theorem a6647 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0166.g6647 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6648 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0166.g6648 ⟨trivial, trivial, trivial, a6647, trivial⟩

theorem a6649 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0166.g6649 ⟨trivial, trivial, trivial⟩

theorem a6650 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0166.g6650 ⟨trivial, trivial, trivial, trivial⟩

theorem a6651 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0166.g6651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6652 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 47 Block0166.g6652 ⟨a6651, trivial, a6650, trivial, trivial, trivial, trivial, trivial⟩

theorem a6653 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0166.g6653 ⟨a6652, a6649, trivial, a6648, trivial, trivial⟩

theorem a6654 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0166.g6654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6655 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0166.g6655 ⟨trivial, trivial, trivial, a6654, trivial, trivial⟩

theorem a6656 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0166.g6656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6657 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0166.g6657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6658 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0166.g6658 ⟨trivial, a6657, trivial⟩

theorem a6659 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0166.g6659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6660 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0166.g6660 ⟨a6659, a6658, trivial, a6656, trivial, trivial, a6655, trivial⟩

theorem a6661 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0166.g6661 ⟨a6660, a6653, trivial⟩

theorem a6662 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0166.g6662 ⟨trivial, a6661, trivial⟩

theorem a6663 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0166.g6663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6664 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0166.g6664 ⟨trivial, a6663, trivial⟩

theorem a6665 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0166.g6665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6666 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0166.g6666 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6667 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0166.g6667 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6668 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0166.g6668 ⟨trivial, a6667, trivial⟩

theorem a6669 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0166.g6669 ⟨trivial, a6668, a6666, trivial⟩

theorem a6670 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0166.g6670 ⟨trivial, a6669, trivial⟩

theorem a6671 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0166.g6671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6672 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0166.g6672 ⟨a6671, a6670, trivial, trivial, a6665, trivial, trivial, a6664, trivial⟩

theorem a6673 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0166.g6673 ⟨a6672, a6662, a6646, a6643, trivial, trivial⟩

theorem a6674 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0166.g6674 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6675 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0166.g6675 ⟨trivial, a6674, trivial⟩

theorem a6676 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0166.g6676 ⟨a6675, a6673, trivial⟩

theorem a6677 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0166.g6677 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6678 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0166.g6678 ⟨trivial, trivial, trivial, a6677, trivial, trivial⟩

theorem a6679 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0166.g6679 ⟨trivial, a6678, trivial⟩

theorem a6680 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0167.g6680 ⟨trivial, a6679, trivial⟩

theorem a6681 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0167.g6681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6682 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0167.g6682 ⟨a6681, a6680, trivial, trivial, trivial, trivial⟩

theorem a6683 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0167.g6683 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6684 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0167.g6684 ⟨a6683, trivial⟩

theorem a6685 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0167.g6685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6686 : GoodAt (mkPar 11 4) tab11 [1, 2, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0167.g6686 ⟨a6685, trivial⟩

theorem a6687 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0167.g6687 ⟨trivial, a6686, a6684, trivial⟩

theorem a6688 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0167.g6688 ⟨trivial, trivial, trivial, trivial⟩

theorem a6689 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0167.g6689 ⟨trivial, a6688, trivial⟩

theorem a6690 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0167.g6690 ⟨trivial, a6689, trivial, trivial, trivial, trivial⟩

theorem a6691 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0167.g6691 ⟨trivial, trivial, a6690, trivial⟩

theorem a6692 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0167.g6692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6693 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0167.g6693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6694 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0167.g6694 ⟨a6693, trivial, a6692, trivial⟩

theorem a6695 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0167.g6695 ⟨trivial, a6694, trivial⟩

theorem a6696 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0167.g6696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6697 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0167.g6697 ⟨a6696, a6695, trivial, trivial, trivial, trivial, trivial⟩

theorem a6698 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0167.g6698 ⟨trivial, a6697, trivial⟩

theorem a6699 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0167.g6699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6700 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0167.g6700 ⟨a6699, trivial⟩

theorem a6701 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0167.g6701 ⟨a6700, trivial, trivial, trivial, trivial, trivial⟩

theorem a6702 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0167.g6702 ⟨a6701, a6698, a6691, a6687, trivial, a6682, trivial⟩

theorem a6703 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0167.g6703 ⟨a6702, a6676, a6642, a6633, trivial, a6626, trivial⟩

theorem a6704 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0167.g6704 ⟨a6703, a6609, a6477, trivial, trivial⟩

theorem a6705 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0167.g6705 ⟨a6704, a6452, trivial⟩

theorem a6706 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0167.g6706 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6707 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0167.g6707 ⟨a6706, trivial, trivial, trivial⟩

theorem a6708 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0167.g6708 ⟨trivial, a6707, trivial⟩

theorem a6709 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0167.g6709 ⟨trivial, a6708, trivial⟩

theorem a6710 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0167.g6710 ⟨trivial, trivial, trivial, trivial⟩

theorem a6711 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0167.g6711 ⟨a6710, trivial, trivial⟩

theorem a6712 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0167.g6712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6713 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0167.g6713 ⟨a6712, trivial, trivial, trivial, trivial⟩

theorem a6714 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0167.g6714 ⟨a6713, a6711, trivial⟩

theorem a6715 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0167.g6715 ⟨a6714, trivial⟩

theorem a6716 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0167.g6716 ⟨trivial, trivial, trivial⟩

theorem a6717 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0167.g6717 ⟨trivial, trivial, a6716, trivial⟩

theorem a6718 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0167.g6718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6719 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0167.g6719 ⟨trivial, a6718, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
