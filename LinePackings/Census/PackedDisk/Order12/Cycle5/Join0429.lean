module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1716
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1717
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1718
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1719
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0428

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a68640 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1716.g68640 ⟨a68639, a68631, a68630, trivial⟩

theorem a68641 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1716.g68641 ⟨trivial, a68640, trivial⟩

theorem a68642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1716.g68642 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68643 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1716.g68643 ⟨trivial, trivial, a68642, trivial⟩

theorem a68644 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1716.g68644 ⟨trivial, trivial, trivial, a68643, trivial⟩

theorem a68645 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1716.g68645 ⟨trivial, trivial, a68644, trivial⟩

theorem a68646 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1716.g68646 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68647 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1716.g68647 ⟨a68646, trivial⟩

theorem a68648 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1716.g68648 ⟨trivial, a68647, trivial, trivial⟩

theorem a68649 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1716.g68649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68650 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1716.g68650 ⟨trivial, trivial, a68649, trivial⟩

theorem a68651 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1716.g68651 ⟨trivial, trivial, trivial, a68650, trivial⟩

theorem a68652 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1716.g68652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68653 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1716.g68653 ⟨trivial, trivial, a68652, trivial⟩

theorem a68654 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1716.g68654 ⟨trivial, trivial, trivial, a68653, trivial⟩

theorem a68655 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1716.g68655 ⟨trivial, a68654, trivial⟩

theorem a68656 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1716.g68656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68657 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1716.g68657 ⟨a68656, a68655, trivial, a68651, trivial⟩

theorem a68658 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1716.g68658 ⟨trivial, a68657, trivial⟩

theorem a68659 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1716.g68659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68660 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1716.g68660 ⟨a68659, trivial⟩

theorem a68661 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1716.g68661 ⟨a68660, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68662 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1716.g68662 ⟨a68661, a68658, trivial, a68648, trivial, trivial, a68645, trivial⟩

theorem a68663 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1716.g68663 ⟨a68662, a68641, a68623, trivial, trivial⟩

theorem a68664 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1716.g68664 ⟨a68663, trivial, trivial⟩

theorem a68665 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1716.g68665 ⟨trivial, trivial, trivial, trivial⟩

theorem a68666 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1716.g68666 ⟨trivial, a68665, trivial⟩

theorem a68667 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1716.g68667 ⟨trivial, a68666, trivial, trivial, trivial, trivial, trivial⟩

theorem a68668 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1716.g68668 ⟨a68667, trivial, trivial⟩

theorem a68669 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1716.g68669 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68670 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1716.g68670 ⟨trivial, a68669, trivial⟩

theorem a68671 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1716.g68671 ⟨trivial, a68670, trivial, trivial, trivial⟩

theorem a68672 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1716.g68672 ⟨trivial, a68671, trivial⟩

theorem a68673 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1716.g68673 ⟨trivial, a68672, trivial, trivial, trivial, trivial, trivial⟩

theorem a68674 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1716.g68674 ⟨a68673, trivial, trivial, a68668, trivial⟩

theorem a68675 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1716.g68675 ⟨a68674, a68664, trivial⟩

theorem a68676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1716.g68676 ⟨trivial, trivial, trivial, trivial⟩

theorem a68677 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1716.g68677 ⟨trivial, trivial, trivial, trivial⟩

theorem a68678 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1716.g68678 ⟨trivial, a68677, trivial⟩

theorem a68679 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1716.g68679 ⟨trivial, a68678, trivial, trivial, trivial, trivial, a68676, trivial⟩

theorem a68680 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1717.g68680 ⟨a68679, trivial, trivial⟩

theorem a68681 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1717.g68681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68682 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1717.g68682 ⟨a68681, trivial, a68680, trivial⟩

theorem a68683 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1717.g68683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68684 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1717.g68684 ⟨trivial, trivial, trivial⟩

theorem a68685 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1717.g68685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68686 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1717.g68686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a68685, trivial⟩

theorem a68687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1717.g68687 ⟨a68686, a68684, a68683, trivial⟩

theorem a68688 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68688 ⟨trivial, a68687, trivial⟩

theorem a68689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1717.g68689 ⟨trivial, trivial, trivial, trivial⟩

theorem a68690 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1717.g68690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68691 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68691 ⟨trivial, a68690, trivial⟩

theorem a68692 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1717.g68692 ⟨trivial, a68691, trivial, trivial, trivial, trivial, a68689, trivial⟩

theorem a68693 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1717.g68693 ⟨a68692, a68688, trivial, trivial⟩

theorem a68694 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1717.g68694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68695 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1717.g68695 ⟨trivial, trivial, trivial, trivial, a68694, trivial⟩

theorem a68696 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1717.g68696 ⟨a68695, a68693, trivial⟩

theorem a68697 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68697 ⟨trivial, a68696, trivial⟩

theorem a68698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1717.g68698 ⟨trivial, trivial, trivial, trivial⟩

theorem a68699 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68699 ⟨trivial, a68698, trivial⟩

theorem a68700 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1717.g68700 ⟨trivial, a68699, trivial, trivial⟩

theorem a68701 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1717.g68701 ⟨trivial, trivial, trivial, a68700, trivial⟩

theorem a68702 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1717.g68702 ⟨trivial, trivial, trivial, trivial⟩

theorem a68703 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68703 ⟨trivial, a68702, trivial⟩

theorem a68704 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1717.g68704 ⟨trivial, a68703, trivial, trivial, trivial⟩

theorem a68705 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1717.g68705 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68706 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68706 ⟨trivial, a68705, trivial⟩

theorem a68707 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1717.g68707 ⟨trivial, a68706, a68704, trivial⟩

theorem a68708 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68708 ⟨trivial, a68707, trivial⟩

theorem a68709 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1717.g68709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68710 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1717.g68710 ⟨a68709, a68708, trivial, trivial, trivial, trivial, trivial, a68701, trivial⟩

theorem a68711 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1717.g68711 ⟨a68710, a68697, trivial, trivial, a68682, trivial⟩

theorem a68712 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1717.g68712 ⟨a68711, a68675, trivial⟩

theorem a68713 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1717.g68713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1717.g68714 ⟨a68713, trivial, trivial⟩

theorem a68715 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68715 ⟨trivial, a68714, trivial⟩

theorem a68716 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1717.g68716 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68717 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1717.g68717 ⟨a68716, a68715, trivial⟩

theorem a68718 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1717.g68718 ⟨trivial, a68717, trivial⟩

theorem a68719 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1717.g68719 ⟨a68718, a68712, trivial⟩

theorem a68720 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1718.g68720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1718.g68721 ⟨trivial, trivial, trivial, trivial⟩

theorem a68722 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1718.g68722 ⟨trivial, trivial, trivial, a68721, trivial⟩

theorem a68723 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1718.g68723 ⟨trivial, trivial, a68722, trivial⟩

theorem a68724 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68724 ⟨trivial, a68723, trivial⟩

theorem a68725 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1718.g68725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68726 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1718.g68726 ⟨a68725, a68724, a68720, trivial, trivial⟩

theorem a68727 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1718.g68727 ⟨a68726, trivial, trivial⟩

theorem a68728 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1718.g68728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68729 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1718.g68729 ⟨a68728, trivial, trivial⟩

theorem a68730 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68730 ⟨trivial, a68729, trivial⟩

theorem a68731 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1718.g68731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68732 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1718.g68732 ⟨a68731, a68730, a68727, trivial⟩

theorem a68733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1718.g68733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68734 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1718.g68734 ⟨a68733, trivial, trivial⟩

theorem a68735 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1718.g68735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68736 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1718.g68736 ⟨a68735, trivial, a68734, trivial⟩

theorem a68737 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68737 ⟨trivial, a68736, trivial⟩

theorem a68738 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1718.g68738 ⟨trivial, trivial, trivial, trivial⟩

theorem a68739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68739 ⟨trivial, a68738, trivial⟩

theorem a68740 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1718.g68740 ⟨trivial, a68739, trivial, trivial⟩

theorem a68741 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1718.g68741 ⟨trivial, trivial, trivial, a68740, trivial⟩

theorem a68742 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68742 ⟨trivial, a68741, trivial⟩

theorem a68743 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1718.g68743 ⟨trivial, a68742, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68744 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1718.g68744 ⟨a68743, a68737, trivial, a68732, trivial⟩

theorem a68745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1718.g68745 ⟨trivial, trivial, trivial⟩

theorem a68746 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1718.g68746 ⟨trivial, a68745, trivial, trivial⟩

theorem a68747 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68747 ⟨trivial, a68746, trivial⟩

theorem a68748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1718.g68748 ⟨trivial, trivial, trivial, trivial⟩

theorem a68749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68749 ⟨trivial, a68748, trivial⟩

theorem a68750 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1718.g68750 ⟨trivial, a68749, trivial, trivial⟩

theorem a68751 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1718.g68751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68752 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1718.g68752 ⟨a68751, a68750, trivial⟩

theorem a68753 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68753 ⟨trivial, a68752, trivial⟩

theorem a68754 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1718.g68754 ⟨trivial, a68753, trivial, a68747, trivial⟩

theorem a68755 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1718.g68755 ⟨trivial, trivial, trivial, trivial⟩

theorem a68756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68756 ⟨trivial, a68755, trivial⟩

theorem a68757 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1718.g68757 ⟨trivial, a68756, trivial, trivial⟩

theorem a68758 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68758 ⟨trivial, a68757, trivial⟩

theorem a68759 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1718.g68759 ⟨trivial, a68758, trivial⟩

theorem a68760 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1719.g68760 ⟨trivial, a68759, trivial, a68754, trivial⟩

theorem a68761 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1719.g68761 ⟨trivial, trivial, trivial, trivial⟩

theorem a68762 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1719.g68762 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68763 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1719.g68763 ⟨a68762, trivial, trivial⟩

theorem a68764 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68764 ⟨trivial, a68763, trivial⟩

theorem a68765 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1719.g68765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68766 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1719.g68766 ⟨a68765, trivial, trivial⟩

theorem a68767 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68767 ⟨trivial, a68766, trivial⟩

theorem a68768 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68768 ⟨trivial, a68767, trivial⟩

theorem a68769 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1719.g68769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68770 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1719.g68770 ⟨a68769, a68768, a68764, trivial⟩

theorem a68771 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68771 ⟨trivial, a68770, trivial⟩

theorem a68772 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1719.g68772 ⟨trivial, a68771, trivial, a68761, trivial⟩

theorem a68773 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1719.g68773 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68774 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1719.g68774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68775 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1719.g68775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68776 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1719.g68776 ⟨a68775, trivial, a68774, trivial⟩

theorem a68777 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68777 ⟨trivial, a68776, trivial⟩

theorem a68778 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1719.g68778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68779 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block1719.g68779 ⟨a68778, a68777, trivial, a68773, trivial, trivial⟩

theorem a68780 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1719.g68780 ⟨a68779, trivial, trivial⟩

theorem a68781 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1719.g68781 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68782 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1719.g68782 ⟨a68781, a68780, trivial⟩

theorem a68783 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1719.g68783 ⟨trivial, trivial, trivial, trivial⟩

theorem a68784 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1719.g68784 ⟨trivial, trivial, trivial, trivial⟩

theorem a68785 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68785 ⟨trivial, a68784, trivial⟩

theorem a68786 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68786 ⟨trivial, a68785, trivial⟩

theorem a68787 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1719.g68787 ⟨trivial, trivial, trivial, trivial⟩

theorem a68788 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68788 ⟨trivial, a68787, trivial⟩

theorem a68789 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1719.g68789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68790 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1719.g68790 ⟨a68789, a68788, a68786, trivial, trivial, trivial, a68783, trivial⟩

theorem a68791 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1719.g68791 ⟨a68790, trivial, trivial⟩

theorem a68792 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1719.g68792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1719.g68793 ⟨a68792, a68791, trivial⟩

theorem a68794 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68794 ⟨trivial, a68793, trivial⟩

theorem a68795 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1719.g68795 ⟨trivial, trivial, trivial, trivial⟩

theorem a68796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1719.g68796 ⟨trivial, trivial, trivial, trivial⟩

theorem a68797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1719.g68797 ⟨trivial, a68796, trivial⟩

theorem a68798 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1719.g68798 ⟨trivial, a68797, trivial, trivial⟩

theorem a68799 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1719.g68799 ⟨trivial, trivial, a68798, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
