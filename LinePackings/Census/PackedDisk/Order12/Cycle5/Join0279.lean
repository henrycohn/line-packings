module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1116
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1117
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1118
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1119
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0277
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0278

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a44640 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1116.g44640 ⟨trivial, a44639, a44635, trivial, trivial, trivial⟩

theorem a44641 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1116.g44641 ⟨a44640, a44631, a44620, trivial⟩

theorem a44642 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1116.g44642 ⟨trivial, trivial, trivial, trivial⟩

theorem a44643 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44643 ⟨trivial, a44642, trivial⟩

theorem a44644 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1116.g44644 ⟨a44643, a44641, trivial⟩

theorem a44645 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1116.g44645 ⟨trivial, trivial, trivial, trivial⟩

theorem a44646 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1116.g44646 ⟨trivial, trivial, trivial, trivial⟩

theorem a44647 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44647 ⟨trivial, a44646, trivial⟩

theorem a44648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1116.g44648 ⟨trivial, a44647, trivial, a44645, trivial⟩

theorem a44649 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1116.g44649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44650 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44650 ⟨trivial, a44649, trivial⟩

theorem a44651 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1116.g44651 ⟨trivial, a44650, trivial, trivial, trivial⟩

theorem a44652 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1116.g44652 ⟨trivial, trivial, trivial, trivial⟩

theorem a44653 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1116.g44653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44654 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44654 ⟨trivial, a44653, trivial⟩

theorem a44655 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1116.g44655 ⟨trivial, a44654, a44652, trivial, trivial⟩

theorem a44656 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44656 ⟨trivial, a44655, trivial⟩

theorem a44657 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1116.g44657 ⟨trivial, a44656, trivial, a44651, trivial⟩

theorem a44658 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44658 ⟨trivial, a44657, trivial⟩

theorem a44659 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1116.g44659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44660 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1116.g44660 ⟨a44659, a44658, trivial, trivial, trivial, a44648, trivial⟩

theorem a44661 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1116.g44661 ⟨a44660, a44644, a44606, trivial⟩

theorem a44662 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1116.g44662 ⟨a44661, trivial⟩

theorem a44663 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1116.g44663 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44664 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44664 ⟨trivial, a44663, trivial⟩

theorem a44665 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44665 ⟨trivial, a44664, trivial⟩

theorem a44666 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1116.g44666 ⟨trivial, a44665, trivial, trivial⟩

theorem a44667 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44667 ⟨trivial, a44666, trivial⟩

theorem a44668 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1116.g44668 ⟨trivial, a44667, trivial, trivial⟩

theorem a44669 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1116.g44669 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44670 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44670 ⟨trivial, a44669, trivial⟩

theorem a44671 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44671 ⟨trivial, a44670, trivial⟩

theorem a44672 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1116.g44672 ⟨trivial, a44671, trivial, trivial⟩

theorem a44673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1116.g44673 ⟨trivial, trivial, trivial, trivial⟩

theorem a44674 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44674 ⟨trivial, a44673, trivial⟩

theorem a44675 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1116.g44675 ⟨trivial, a44674, a44672, trivial⟩

theorem a44676 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1116.g44676 ⟨trivial, a44675, trivial⟩

theorem a44677 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1116.g44677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44678 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1116.g44678 ⟨a44677, a44676, trivial, a44668, trivial⟩

theorem a44679 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1116.g44679 ⟨a44678, trivial⟩

theorem a44680 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 10 Block1117.g44680 ⟨a44679, a44662, trivial, a44571, trivial, a44560, trivial⟩

theorem a44681 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1117.g44681 ⟨a44680, a44542, trivial, a44473, trivial⟩

theorem a44682 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1117.g44682 ⟨a44681, trivial, trivial⟩

theorem a44683 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1117.g44683 ⟨a44682, a44439, trivial⟩

theorem a44684 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1117.g44684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44685 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1117.g44685 ⟨a44684, trivial, trivial, trivial, trivial, trivial⟩

theorem a44686 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1117.g44686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44687 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1117.g44687 ⟨a44686, trivial, a44685, trivial⟩

theorem a44688 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44688 ⟨trivial, a44687, trivial⟩

theorem a44689 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1117.g44689 ⟨trivial, trivial, trivial, trivial⟩

theorem a44690 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1117.g44690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44691 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44691 ⟨trivial, a44690, trivial⟩

theorem a44692 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1117.g44692 ⟨trivial, a44691, trivial, trivial, trivial, trivial, trivial, a44689, trivial⟩

theorem a44693 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1117.g44693 ⟨a44692, a44688, trivial, trivial, trivial, trivial, trivial⟩

theorem a44694 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1117.g44694 ⟨trivial, trivial, trivial, trivial⟩

theorem a44695 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44695 ⟨trivial, a44694, trivial⟩

theorem a44696 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44696 ⟨trivial, a44695, trivial⟩

theorem a44697 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1117.g44697 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44698 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1117.g44698 ⟨trivial, trivial, a44697, trivial⟩

theorem a44699 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44699 ⟨trivial, a44698, trivial⟩

theorem a44700 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1117.g44700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44701 : GoodAt (mkPar 12 5) tab12 [5, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1117.g44701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a44700, trivial⟩

theorem a44702 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block1117.g44702 ⟨a44701, a44699, a44696, trivial, trivial, trivial, trivial⟩

theorem a44703 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44703 ⟨trivial, a44702, trivial⟩

theorem a44704 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1117.g44704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44705 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1117.g44705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44706 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44706 ⟨trivial, a44705, trivial⟩

theorem a44707 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1117.g44707 ⟨trivial, a44706, trivial, trivial, trivial, trivial, trivial, a44704, trivial⟩

theorem a44708 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1117.g44708 ⟨a44707, a44703, trivial, a44693, trivial⟩

theorem a44709 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1117.g44709 ⟨trivial, trivial, trivial, trivial⟩

theorem a44710 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44710 ⟨trivial, a44709, trivial⟩

theorem a44711 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1117.g44711 ⟨trivial, a44710, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44712 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1117.g44712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44713 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44713 ⟨trivial, a44712, trivial⟩

theorem a44714 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1117.g44714 ⟨trivial, a44713, trivial, trivial, a44711, trivial⟩

theorem a44715 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1117.g44715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44716 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1117.g44716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44717 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44717 ⟨trivial, a44716, trivial⟩

theorem a44718 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1117.g44718 ⟨trivial, a44717, trivial, trivial, a44715, trivial⟩

theorem a44719 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1117.g44719 ⟨trivial, a44718, trivial⟩

theorem a44720 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1118.g44720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44721 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1118.g44721 ⟨a44720, a44719, trivial, trivial, trivial, trivial, a44714, trivial⟩

theorem a44722 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1118.g44722 ⟨a44721, trivial, a44708, trivial⟩

theorem a44723 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1118.g44723 ⟨a44722, trivial⟩

theorem a44724 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1118.g44724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44725 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1118.g44725 ⟨trivial, trivial, a44724, trivial⟩

theorem a44726 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1118.g44726 ⟨trivial, a44725, trivial⟩

theorem a44727 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1118.g44727 ⟨trivial, a44726, trivial, trivial, trivial, trivial, trivial⟩

theorem a44728 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1118.g44728 ⟨trivial, trivial, trivial, trivial⟩

theorem a44729 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1118.g44729 ⟨trivial, a44728, trivial⟩

theorem a44730 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1118.g44730 ⟨trivial, a44729, trivial, trivial, trivial, trivial, trivial⟩

theorem a44731 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1118.g44731 ⟨trivial, a44730, trivial⟩

theorem a44732 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1118.g44732 ⟨trivial, a44731, trivial, a44727, trivial⟩

theorem a44733 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1118.g44733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44734 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1118.g44734 ⟨a44733, trivial, a44732, trivial⟩

theorem a44735 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1118.g44735 ⟨a44734, trivial⟩

theorem a44736 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1118.g44736 ⟨a44735, a44723, trivial, trivial, trivial⟩

theorem a44737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1118.g44737 ⟨a44736, trivial, trivial⟩

theorem a44738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1118.g44738 ⟨a44737, trivial⟩

theorem a44739 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1118.g44739 ⟨trivial, trivial, trivial, trivial⟩

theorem a44740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1118.g44740 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44741 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1118.g44741 ⟨trivial, trivial, trivial, a44740, trivial⟩

theorem a44742 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1118.g44742 ⟨trivial, trivial, trivial, a44741, trivial⟩

theorem a44743 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1118.g44743 ⟨trivial, a44742, trivial⟩

theorem a44744 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1118.g44744 ⟨trivial, a44743, trivial, trivial, trivial⟩

theorem a44745 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1118.g44745 ⟨a44744, trivial⟩

theorem a44746 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1118.g44746 ⟨trivial, a44745, trivial, trivial, trivial, a44739, trivial⟩

theorem a44747 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1118.g44747 ⟨a44746, trivial, trivial, trivial, trivial⟩

theorem a44748 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1118.g44748 ⟨a44747, trivial, trivial⟩

theorem a44749 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1118.g44749 ⟨a44748, a44738, trivial⟩

theorem a44750 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1118.g44750 ⟨trivial, trivial, trivial, trivial⟩

theorem a44751 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1118.g44751 ⟨trivial, a44750, trivial⟩

theorem a44752 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1118.g44752 ⟨trivial, a44751, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44753 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1118.g44753 ⟨a44752, trivial, trivial, trivial, trivial⟩

theorem a44754 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1118.g44754 ⟨a44753, trivial, trivial⟩

theorem a44755 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1118.g44755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1118.g44756 ⟨a44755, a44754, trivial⟩

theorem a44757 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1118.g44757 ⟨trivial, trivial, trivial, trivial⟩

theorem a44758 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1118.g44758 ⟨trivial, trivial, trivial, trivial⟩

theorem a44759 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1118.g44759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44760 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1119.g44760 ⟨a44759, trivial, a44758, trivial⟩

theorem a44761 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44761 ⟨trivial, a44760, trivial⟩

theorem a44762 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1119.g44762 ⟨trivial, a44761, trivial, trivial⟩

theorem a44763 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44763 ⟨trivial, a44762, trivial⟩

theorem a44764 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44764 ⟨trivial, a44763, trivial⟩

theorem a44765 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1119.g44765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44766 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44766 ⟨trivial, a44765, trivial⟩

theorem a44767 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1119.g44767 ⟨trivial, a44766, trivial, trivial, trivial⟩

theorem a44768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1119.g44768 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44769 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44769 ⟨trivial, a44768, trivial⟩

theorem a44770 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1119.g44770 ⟨trivial, a44769, a44767, trivial⟩

theorem a44771 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1119.g44771 ⟨a44770, trivial⟩

theorem a44772 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1119.g44772 ⟨trivial, a44771, trivial, trivial⟩

theorem a44773 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1119.g44773 ⟨trivial, trivial, trivial, trivial⟩

theorem a44774 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44774 ⟨trivial, a44773, trivial⟩

theorem a44775 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1119.g44775 ⟨trivial, a44774, trivial, trivial, trivial⟩

theorem a44776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1119.g44776 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44777 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44777 ⟨trivial, a44776, trivial⟩

theorem a44778 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1119.g44778 ⟨trivial, a44777, a44775, trivial⟩

theorem a44779 : GoodAt (mkPar 12 5) tab12 [6, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44779 ⟨trivial, a44778, trivial⟩

theorem a44780 : GoodAt (mkPar 12 5) tab12 [7, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1119.g44780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44781 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 47 Block1119.g44781 ⟨a44780, a44779, trivial, a44772, trivial, trivial, trivial, trivial, trivial⟩

theorem a44782 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1119.g44782 ⟨a44781, a44764, trivial, trivial, a44757, trivial⟩

theorem a44783 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1119.g44783 ⟨a44782, trivial, trivial, a44756, trivial⟩

theorem a44784 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1119.g44784 ⟨a44783, a44749, trivial⟩

theorem a44785 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1119.g44785 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44786 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1119.g44786 ⟨trivial, trivial, a44785, trivial⟩

theorem a44787 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1119.g44787 ⟨a44786, trivial⟩

theorem a44788 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1119.g44788 ⟨trivial, a44787, trivial, trivial⟩

theorem a44789 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1119.g44789 ⟨trivial, trivial, trivial⟩

theorem a44790 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44790 ⟨trivial, a44789, trivial⟩

theorem a44791 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1119.g44791 ⟨trivial, a44790, trivial, trivial, trivial, trivial⟩

theorem a44792 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1119.g44792 ⟨trivial, trivial, a44791, trivial⟩

theorem a44793 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1119.g44793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44794 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1119.g44794 ⟨trivial, a44793, a44792, trivial⟩

theorem a44795 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1119.g44795 ⟨trivial, a44794, trivial⟩

theorem a44796 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1119.g44796 ⟨trivial, trivial, trivial, trivial⟩

theorem a44797 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1119.g44797 ⟨a44796, trivial⟩

theorem a44798 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1119.g44798 ⟨a44797, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44799 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 15 Block1119.g44799 ⟨a44798, a44795, a44788, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
