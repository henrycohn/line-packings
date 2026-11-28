module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1316
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1317
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1318
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1319
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0328

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a52640 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1316.g52640 ⟨trivial, trivial, trivial, trivial⟩

theorem a52641 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1316.g52641 ⟨trivial, trivial, trivial, trivial⟩

theorem a52642 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1316.g52642 ⟨trivial, a52641, trivial⟩

theorem a52643 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1316.g52643 ⟨trivial, a52642, trivial, trivial, trivial⟩

theorem a52644 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1316.g52644 ⟨a52643, trivial⟩

theorem a52645 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1316.g52645 ⟨trivial, trivial, trivial⟩

theorem a52646 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1316.g52646 ⟨trivial, a52645, trivial⟩

theorem a52647 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1316.g52647 ⟨trivial, a52646, trivial, trivial⟩

theorem a52648 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1316.g52648 ⟨trivial, a52647, trivial⟩

theorem a52649 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1316.g52649 ⟨trivial, a52648, trivial, trivial⟩

theorem a52650 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1316.g52650 ⟨trivial, trivial, trivial⟩

theorem a52651 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1316.g52651 ⟨trivial, a52650, trivial, trivial⟩

theorem a52652 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1316.g52652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52653 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1316.g52653 ⟨a52652, a52651, trivial, trivial⟩

theorem a52654 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1316.g52654 ⟨trivial, trivial, trivial⟩

theorem a52655 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1316.g52655 ⟨trivial, a52654, trivial⟩

theorem a52656 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1316.g52656 ⟨trivial, a52655, trivial, trivial⟩

theorem a52657 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1316.g52657 ⟨trivial, a52656, trivial⟩

theorem a52658 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1316.g52658 ⟨trivial, a52657, a52653, trivial⟩

theorem a52659 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1316.g52659 ⟨trivial, a52658, trivial⟩

theorem a52660 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1316.g52660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52661 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1316.g52661 ⟨a52660, a52659, trivial, a52649, trivial⟩

theorem a52662 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1316.g52662 ⟨a52661, trivial⟩

theorem a52663 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block1316.g52663 ⟨trivial, a52662, a52644, trivial, trivial, a52640, trivial⟩

theorem a52664 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1316.g52664 ⟨a52663, a52639, a52609, trivial, a52603, trivial⟩

theorem a52665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1316.g52665 ⟨a52664, a52592, trivial, trivial⟩

theorem a52666 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1316.g52666 ⟨a52665, a52533, trivial⟩

theorem a52667 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1316.g52667 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52668 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1316.g52668 ⟨a52667, trivial, trivial, trivial⟩

theorem a52669 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1316.g52669 ⟨trivial, trivial, trivial⟩

theorem a52670 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1316.g52670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52671 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1316.g52671 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52672 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1316.g52672 ⟨a52671, trivial, trivial, trivial, a52670, trivial⟩

theorem a52673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1316.g52673 ⟨a52672, a52669, a52668, trivial⟩

theorem a52674 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1316.g52674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52675 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1316.g52675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52676 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1316.g52676 ⟨trivial, a52675, trivial⟩

theorem a52677 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1316.g52677 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52678 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1316.g52678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a52677, trivial⟩

theorem a52679 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1316.g52679 ⟨a52678, a52676, trivial, a52674, trivial⟩

theorem a52680 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52680 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52681 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1317.g52681 ⟨trivial, a52680, trivial⟩

theorem a52682 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1317.g52682 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52683 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1317.g52683 ⟨trivial, trivial, trivial, trivial, trivial, a52682, trivial⟩

theorem a52684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1317.g52684 ⟨a52683, a52681, trivial, trivial, a52679, trivial⟩

theorem a52685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1317.g52685 ⟨a52684, a52673, trivial⟩

theorem a52686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1317.g52686 ⟨a52685, trivial⟩

theorem a52687 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1317.g52687 ⟨trivial, trivial, trivial, trivial⟩

theorem a52688 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1317.g52688 ⟨trivial, a52687, trivial⟩

theorem a52689 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1317.g52689 ⟨a52688, trivial⟩

theorem a52690 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1317.g52690 ⟨a52689, a52686, trivial⟩

theorem a52691 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52692 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52692 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52693 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1317.g52693 ⟨trivial, a52692, trivial⟩

theorem a52694 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1317.g52694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52695 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1317.g52695 ⟨trivial, trivial, trivial, trivial, trivial, a52694, trivial⟩

theorem a52696 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1317.g52696 ⟨a52695, a52693, a52691, trivial⟩

theorem a52697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52697 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52698 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1317.g52698 ⟨trivial, trivial, trivial, trivial, a52697, trivial⟩

theorem a52699 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1317.g52699 ⟨a52698, a52696, trivial⟩

theorem a52700 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1317.g52700 ⟨a52699, trivial⟩

theorem a52701 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52702 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52703 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1317.g52703 ⟨trivial, a52702, trivial⟩

theorem a52704 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1317.g52704 ⟨trivial, a52703, a52701, trivial⟩

theorem a52705 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1317.g52705 ⟨trivial, a52704, trivial⟩

theorem a52706 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1317.g52706 ⟨a52705, trivial⟩

theorem a52707 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1317.g52707 ⟨a52706, a52700, trivial, trivial, trivial⟩

theorem a52708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1317.g52708 ⟨a52707, a52690, trivial, trivial⟩

theorem a52709 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1317.g52709 ⟨a52708, trivial⟩

theorem a52710 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1317.g52710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52711 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1317.g52711 ⟨a52710, trivial, trivial⟩

theorem a52712 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1317.g52712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52713 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1317.g52713 ⟨a52712, trivial, trivial, trivial⟩

theorem a52714 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52714 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52715 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1317.g52715 ⟨trivial, trivial, trivial, trivial, trivial, a52714, trivial⟩

theorem a52716 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1317.g52716 ⟨a52715, trivial, a52713, trivial⟩

theorem a52717 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1317.g52717 ⟨trivial, a52716, trivial⟩

theorem a52718 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52719 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1317.g52719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52720 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52720 ⟨trivial, a52719, trivial⟩

theorem a52721 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1318.g52721 ⟨trivial, a52720, trivial, trivial, trivial, trivial, trivial, a52718, trivial⟩

theorem a52722 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1318.g52722 ⟨a52721, a52717, trivial, trivial, trivial⟩

theorem a52723 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1318.g52723 ⟨a52722, trivial⟩

theorem a52724 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52724 ⟨trivial, a52723, trivial⟩

theorem a52725 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1318.g52725 ⟨trivial, trivial, trivial⟩

theorem a52726 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52726 ⟨trivial, a52725, trivial⟩

theorem a52727 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52727 ⟨trivial, a52726, trivial⟩

theorem a52728 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1318.g52728 ⟨trivial, a52727, trivial, trivial⟩

theorem a52729 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1318.g52729 ⟨trivial, trivial, trivial, trivial⟩

theorem a52730 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52730 ⟨trivial, a52729, trivial⟩

theorem a52731 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1318.g52731 ⟨trivial, a52730, trivial, trivial, trivial⟩

theorem a52732 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1318.g52732 ⟨a52731, trivial⟩

theorem a52733 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1318.g52733 ⟨trivial, a52732, trivial, trivial, trivial, a52728, trivial⟩

theorem a52734 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1318.g52734 ⟨a52733, a52724, trivial, trivial, a52711, trivial⟩

theorem a52735 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1318.g52735 ⟨a52734, trivial, trivial⟩

theorem a52736 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1318.g52736 ⟨a52735, a52709, trivial⟩

theorem a52737 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1318.g52737 ⟨trivial, trivial, trivial, trivial⟩

theorem a52738 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52738 ⟨trivial, a52737, trivial⟩

theorem a52739 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52739 ⟨trivial, a52738, trivial⟩

theorem a52740 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1318.g52740 ⟨trivial, a52739, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52741 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1318.g52741 ⟨a52740, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52742 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1318.g52742 ⟨a52741, trivial, trivial⟩

theorem a52743 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1318.g52743 ⟨trivial, trivial, trivial, trivial⟩

theorem a52744 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1318.g52744 ⟨trivial, trivial, trivial, trivial, a52743, trivial⟩

theorem a52745 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1318.g52745 ⟨a52744, a52742, trivial⟩

theorem a52746 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1318.g52746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52747 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1318.g52747 ⟨a52746, trivial, trivial⟩

theorem a52748 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1318.g52748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52749 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1318.g52749 ⟨a52748, trivial, trivial⟩

theorem a52750 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52750 ⟨trivial, a52749, trivial⟩

theorem a52751 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1318.g52751 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52752 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1318.g52752 ⟨a52751, a52750, a52747, trivial⟩

theorem a52753 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1318.g52753 ⟨trivial, trivial, trivial⟩

theorem a52754 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1318.g52754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52755 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1318.g52755 ⟨a52754, a52753, trivial⟩

theorem a52756 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1318.g52756 ⟨trivial, a52755, trivial⟩

theorem a52757 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1318.g52757 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52758 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1318.g52758 ⟨a52757, a52756, trivial, trivial, trivial⟩

theorem a52759 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1318.g52759 ⟨trivial, trivial, trivial⟩

theorem a52760 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52760 ⟨trivial, a52759, trivial⟩

theorem a52761 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52761 ⟨trivial, a52760, trivial⟩

theorem a52762 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1319.g52762 ⟨trivial, trivial, trivial⟩

theorem a52763 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1319.g52763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52764 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1319.g52764 ⟨a52763, a52762, trivial⟩

theorem a52765 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52765 ⟨trivial, a52764, trivial⟩

theorem a52766 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1319.g52766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52767 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1319.g52767 ⟨a52766, a52765, a52761, trivial, trivial⟩

theorem a52768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52768 ⟨trivial, a52767, trivial⟩

theorem a52769 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1319.g52769 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52770 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1319.g52770 ⟨trivial, trivial, trivial, trivial, trivial, a52769, trivial⟩

theorem a52771 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1319.g52771 ⟨a52770, a52768, a52758, trivial⟩

theorem a52772 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52772 ⟨trivial, a52771, trivial⟩

theorem a52773 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1319.g52773 ⟨trivial, trivial, trivial, trivial⟩

theorem a52774 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1319.g52774 ⟨a52773, a52772, trivial⟩

theorem a52775 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1319.g52775 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52776 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1319.g52776 ⟨a52775, trivial, trivial⟩

theorem a52777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52777 ⟨trivial, a52776, trivial⟩

theorem a52778 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52778 ⟨trivial, a52777, trivial⟩

theorem a52779 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1319.g52779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52780 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1319.g52780 ⟨a52779, a52778, trivial, trivial⟩

theorem a52781 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1319.g52781 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52782 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1319.g52782 ⟨a52781, a52780, trivial⟩

theorem a52783 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52783 ⟨trivial, a52782, trivial⟩

theorem a52784 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1319.g52784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52785 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1319.g52785 ⟨trivial, trivial, trivial, trivial⟩

theorem a52786 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52786 ⟨trivial, a52785, trivial⟩

theorem a52787 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1319.g52787 ⟨trivial, a52786, trivial, trivial, trivial, trivial⟩

theorem a52788 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1319.g52788 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52789 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52789 ⟨trivial, a52788, trivial⟩

theorem a52790 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1319.g52790 ⟨trivial, a52789, trivial, a52787, trivial⟩

theorem a52791 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1319.g52791 ⟨a52790, trivial⟩

theorem a52792 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52792 ⟨trivial, a52791, trivial⟩

theorem a52793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1319.g52793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52794 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52794 ⟨trivial, a52793, trivial⟩

theorem a52795 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1319.g52795 ⟨trivial, a52794, trivial, trivial⟩

theorem a52796 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1319.g52796 ⟨trivial, a52795, trivial⟩

theorem a52797 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block1319.g52797 ⟨trivial, a52796, a52792, trivial, trivial, trivial, a52784, trivial⟩

theorem a52798 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1319.g52798 ⟨a52797, a52783, a52774, trivial, trivial, a52752, trivial⟩

theorem a52799 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1319.g52799 ⟨a52798, trivial, trivial, a52745, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
