module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0940
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0941
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0942
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0943
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0230
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0231
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0233
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0234

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a37600 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0940.g37600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37601 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0940.g37601 ⟨trivial, trivial, trivial, trivial⟩

theorem a37602 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0940.g37602 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37603 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0940.g37603 ⟨trivial, a37602, trivial⟩

theorem a37604 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 18 Block0940.g37604 ⟨trivial, a37603, a37601, trivial, a37600, trivial⟩

theorem a37605 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0940.g37605 ⟨trivial, a37604, trivial⟩

theorem a37606 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0940.g37606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37607 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0940.g37607 ⟨a37606, a37605, trivial, trivial, a37599, trivial⟩

theorem a37608 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0940.g37608 ⟨trivial, a37607, trivial⟩

theorem a37609 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0940.g37609 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37610 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0940.g37610 ⟨a37609, trivial⟩

theorem a37611 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0940.g37611 ⟨a37610, trivial, trivial, trivial, trivial, trivial⟩

theorem a37612 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0940.g37612 ⟨a37611, trivial⟩

theorem a37613 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block0940.g37613 ⟨a37612, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37614 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0940.g37614 ⟨a37613, a37608, trivial, trivial, trivial, trivial, trivial, a37595, trivial⟩

theorem a37615 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0940.g37615 ⟨a37614, a37589, a37542, trivial, trivial, trivial, trivial, a37541, trivial⟩

theorem a37616 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0940.g37616 ⟨a37615, a37527, a37421, trivial, trivial, trivial, a37419, trivial⟩

theorem a37617 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0940.g37617 ⟨a37616, a37344, trivial, trivial, a37102, trivial⟩

theorem a37618 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0940.g37618 ⟨a37617, a36878, trivial⟩

theorem a37619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0940.g37619 ⟨trivial, trivial, trivial, trivial⟩

theorem a37620 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0940.g37620 ⟨trivial, a37619, trivial⟩

theorem a37621 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0940.g37621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0940.g37622 ⟨a37621, a37620, trivial, trivial⟩

theorem a37623 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0940.g37623 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37624 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0940.g37624 ⟨a37623, a37622, trivial⟩

theorem a37625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0940.g37625 ⟨a37624, trivial⟩

theorem a37626 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0940.g37626 ⟨trivial, a37625, trivial, trivial⟩

theorem a37627 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0940.g37627 ⟨a37626, trivial⟩

theorem a37628 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0940.g37628 ⟨a37627, trivial⟩

theorem a37629 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0940.g37629 ⟨trivial, trivial, trivial, trivial⟩

theorem a37630 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0940.g37630 ⟨trivial, a37629, trivial⟩

theorem a37631 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0940.g37631 ⟨trivial, a37630, trivial, trivial, trivial⟩

theorem a37632 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0940.g37632 ⟨a37631, trivial, trivial⟩

theorem a37633 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0940.g37633 ⟨a37632, a37628, trivial⟩

theorem a37634 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0940.g37634 ⟨trivial, trivial, trivial, trivial⟩

theorem a37635 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0940.g37635 ⟨trivial, a37634, trivial⟩

theorem a37636 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0940.g37636 ⟨trivial, a37635, trivial, trivial, trivial, trivial⟩

theorem a37637 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0940.g37637 ⟨a37636, trivial, trivial, trivial, trivial⟩

theorem a37638 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0940.g37638 ⟨a37637, a37633, trivial⟩

theorem a37639 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0940.g37639 ⟨trivial, trivial, trivial⟩

theorem a37640 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0941.g37640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37641 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block0941.g37641 ⟨a37640, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0941.g37642 ⟨a37641, trivial, a37639, trivial⟩

theorem a37643 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0941.g37643 ⟨trivial, trivial, trivial, trivial⟩

theorem a37644 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0941.g37644 ⟨a37643, trivial, trivial⟩

theorem a37645 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0941.g37645 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37646 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0941.g37646 ⟨a37645, a37644, trivial⟩

theorem a37647 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0941.g37647 ⟨trivial, trivial, trivial, trivial⟩

theorem a37648 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0941.g37648 ⟨trivial, a37647, trivial⟩

theorem a37649 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0941.g37649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37650 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0941.g37650 ⟨a37649, a37648, trivial, trivial, trivial, trivial⟩

theorem a37651 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0941.g37651 ⟨a37650, a37646, trivial⟩

theorem a37652 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0941.g37652 ⟨trivial, a37651, trivial⟩

theorem a37653 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0941.g37653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37654 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0941.g37654 ⟨trivial, trivial, trivial, trivial⟩

theorem a37655 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0941.g37655 ⟨trivial, a37654, trivial⟩

theorem a37656 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0941.g37656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37657 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0941.g37657 ⟨trivial, a37656, trivial⟩

theorem a37658 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0941.g37658 ⟨trivial, a37657, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37659 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0941.g37659 ⟨a37658, a37655, trivial, trivial, trivial, trivial, a37653, trivial⟩

theorem a37660 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0941.g37660 ⟨a37659, a37652, trivial, trivial, a37642, trivial⟩

theorem a37661 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0941.g37661 ⟨a37660, a37638, trivial⟩

theorem a37662 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0941.g37662 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37663 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0941.g37663 ⟨a37662, trivial, trivial⟩

theorem a37664 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0941.g37664 ⟨trivial, a37663, trivial⟩

theorem a37665 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0941.g37665 ⟨a37664, a37661, trivial⟩

theorem a37666 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0941.g37666 ⟨a37665, a37618, trivial⟩

theorem a37667 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0941.g37667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37668 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0941.g37668 ⟨a37667, trivial, trivial, trivial⟩

theorem a37669 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0941.g37669 ⟨trivial, a37668, trivial⟩

theorem a37670 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0941.g37670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37671 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0941.g37671 ⟨a37670, a37669, trivial, trivial, trivial⟩

theorem a37672 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0941.g37672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0941.g37673 ⟨a37672, a37671, trivial⟩

theorem a37674 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0941.g37674 ⟨a37673, trivial⟩

theorem a37675 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0941.g37675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37676 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0941.g37676 ⟨a37675, trivial, trivial, trivial, trivial, trivial⟩

theorem a37677 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0941.g37677 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37678 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0941.g37678 ⟨trivial, a37677, trivial⟩

theorem a37679 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0941.g37679 ⟨trivial, a37678, trivial⟩

theorem a37680 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0942.g37680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37681 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0942.g37681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a37680, trivial⟩

theorem a37682 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0942.g37682 ⟨a37681, a37679, trivial, a37676, trivial⟩

theorem a37683 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37683 ⟨trivial, a37682, trivial⟩

theorem a37684 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0942.g37684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37685 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0942.g37685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37686 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0942.g37686 ⟨trivial, trivial, trivial, trivial, a37685, trivial⟩

theorem a37687 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37687 ⟨trivial, a37686, trivial⟩

theorem a37688 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0942.g37688 ⟨trivial, a37687, trivial, trivial, trivial, trivial, trivial, a37684, trivial⟩

theorem a37689 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0942.g37689 ⟨a37688, a37683, trivial, trivial, trivial⟩

theorem a37690 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0942.g37690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37691 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37691 ⟨trivial, a37690, trivial⟩

theorem a37692 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0942.g37692 ⟨trivial, a37691, trivial, trivial, trivial, trivial⟩

theorem a37693 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0942.g37693 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37694 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37694 ⟨trivial, a37693, trivial⟩

theorem a37695 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0942.g37695 ⟨trivial, a37694, trivial, trivial, trivial, trivial⟩

theorem a37696 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37696 ⟨trivial, a37695, trivial⟩

theorem a37697 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0942.g37697 ⟨trivial, a37696, trivial, trivial, trivial, a37692, trivial⟩

theorem a37698 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0942.g37698 ⟨a37697, a37689, trivial⟩

theorem a37699 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0942.g37699 ⟨a37698, trivial⟩

theorem a37700 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0942.g37700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37701 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0942.g37701 ⟨trivial, trivial, trivial, a37700, trivial⟩

theorem a37702 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37702 ⟨trivial, a37701, trivial⟩

theorem a37703 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0942.g37703 ⟨trivial, a37702, trivial, trivial, trivial⟩

theorem a37704 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37704 ⟨trivial, a37703, trivial⟩

theorem a37705 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0942.g37705 ⟨a37704, trivial⟩

theorem a37706 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0942.g37706 ⟨a37705, a37699, a37674, trivial, trivial⟩

theorem a37707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0942.g37707 ⟨a37706, trivial⟩

theorem a37708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0942.g37708 ⟨a37707, trivial⟩

theorem a37709 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0942.g37709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37710 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0942.g37710 ⟨a37709, trivial, trivial, trivial⟩

theorem a37711 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37711 ⟨trivial, a37710, trivial⟩

theorem a37712 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37712 ⟨trivial, a37711, trivial⟩

theorem a37713 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0942.g37713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37714 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0942.g37714 ⟨a37713, a37712, trivial, trivial⟩

theorem a37715 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37715 ⟨trivial, a37714, trivial⟩

theorem a37716 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0942.g37716 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37717 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0942.g37717 ⟨trivial, trivial, a37716, trivial⟩

theorem a37718 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0942.g37718 ⟨trivial, a37717, trivial⟩

theorem a37719 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0942.g37719 ⟨trivial, a37718, trivial, trivial, trivial⟩

theorem a37720 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0943.g37720 ⟨a37719, trivial⟩

theorem a37721 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0943.g37721 ⟨trivial, a37720, trivial, trivial, trivial, trivial, trivial⟩

theorem a37722 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0943.g37722 ⟨a37721, a37715, trivial, trivial, trivial⟩

theorem a37723 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0943.g37723 ⟨a37722, trivial, trivial⟩

theorem a37724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0943.g37724 ⟨a37723, a37708, trivial⟩

theorem a37725 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0943.g37725 ⟨trivial, trivial, trivial, trivial⟩

theorem a37726 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0943.g37726 ⟨trivial, a37725, trivial⟩

theorem a37727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0943.g37727 ⟨trivial, trivial, trivial, trivial⟩

theorem a37728 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0943.g37728 ⟨a37727, trivial⟩

theorem a37729 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0943.g37729 ⟨trivial, a37728, trivial, trivial⟩

theorem a37730 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0943.g37730 ⟨trivial, trivial, a37729, trivial⟩

theorem a37731 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0943.g37731 ⟨trivial, trivial, trivial⟩

theorem a37732 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0943.g37732 ⟨trivial, a37731, trivial⟩

theorem a37733 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0943.g37733 ⟨trivial, a37732, trivial, trivial⟩

theorem a37734 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0943.g37734 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0943.g37735 ⟨trivial, trivial, a37734, trivial⟩

theorem a37736 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0943.g37736 ⟨trivial, a37735, trivial⟩

theorem a37737 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0943.g37737 ⟨trivial, a37736, trivial, trivial, trivial⟩

theorem a37738 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0943.g37738 ⟨trivial, a37737, trivial⟩

theorem a37739 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0943.g37739 ⟨trivial, a37738, trivial⟩

theorem a37740 : GoodAt (mkPar 12 5) tab12 [7, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0943.g37740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37741 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 15 Block0943.g37741 ⟨a37740, a37739, a37733, a37730, trivial, trivial, trivial, trivial, trivial⟩

theorem a37742 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0943.g37742 ⟨a37741, trivial, trivial, a37726, trivial⟩

theorem a37743 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0943.g37743 ⟨a37742, trivial, trivial⟩

theorem a37744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0943.g37744 ⟨trivial, trivial, trivial, trivial⟩

theorem a37745 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0943.g37745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37746 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0943.g37746 ⟨a37745, trivial, trivial, trivial, a37744, trivial⟩

theorem a37747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0943.g37747 ⟨a37746, a37743, trivial⟩

theorem a37748 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0943.g37748 ⟨trivial, trivial, trivial, trivial⟩

theorem a37749 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0943.g37749 ⟨trivial, a37748, trivial⟩

theorem a37750 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0943.g37750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37751 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0943.g37751 ⟨a37750, trivial, trivial, trivial⟩

theorem a37752 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0943.g37752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37753 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0943.g37753 ⟨a37752, a37751, trivial⟩

theorem a37754 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0943.g37754 ⟨trivial, a37753, trivial⟩

theorem a37755 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0943.g37755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37756 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0943.g37756 ⟨trivial, trivial, a37755, trivial⟩

theorem a37757 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0943.g37757 ⟨trivial, a37756, trivial⟩

theorem a37758 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0943.g37758 ⟨trivial, a37757, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37759 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0943.g37759 ⟨a37758, a37754, trivial, trivial, a37749, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
