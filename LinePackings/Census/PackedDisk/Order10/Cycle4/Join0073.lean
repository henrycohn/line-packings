module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0292
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0293
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0294
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0295
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0072

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a11680 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0292.g11680 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11681 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0292.g11681 ⟨trivial, trivial, a11680, trivial⟩

theorem a11682 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11682 ⟨trivial, a11681, trivial⟩

theorem a11683 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0292.g11683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11684 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0292.g11684 ⟨a11683, a11682, trivial, trivial, trivial, trivial, trivial, a11679, trivial⟩

theorem a11685 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0292.g11685 ⟨a11684, a11677, trivial, trivial, trivial, a11669, trivial⟩

theorem a11686 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0292.g11686 ⟨a11685, a11664, trivial⟩

theorem a11687 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0292.g11687 ⟨trivial, trivial, trivial⟩

theorem a11688 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0292.g11688 ⟨trivial, trivial, trivial, trivial⟩

theorem a11689 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11689 ⟨trivial, a11688, trivial⟩

theorem a11690 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0292.g11690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11691 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0292.g11691 ⟨a11690, a11689, trivial, trivial, trivial⟩

theorem a11692 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0292.g11692 ⟨a11691, a11687, trivial⟩

theorem a11693 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0292.g11693 ⟨trivial, trivial, trivial⟩

theorem a11694 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0292.g11694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11695 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0292.g11695 ⟨a11694, trivial, a11693, trivial⟩

theorem a11696 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0292.g11696 ⟨trivial, trivial, trivial, trivial⟩

theorem a11697 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0292.g11697 ⟨trivial, trivial, trivial, trivial⟩

theorem a11698 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11698 ⟨trivial, a11697, trivial⟩

theorem a11699 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0292.g11699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11700 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0292.g11700 ⟨a11699, a11698, a11696, trivial⟩

theorem a11701 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11701 ⟨trivial, a11700, trivial⟩

theorem a11702 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0292.g11702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11703 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0292.g11703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11704 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11704 ⟨trivial, a11703, trivial⟩

theorem a11705 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0292.g11705 ⟨trivial, a11704, trivial, trivial, trivial, trivial, a11702, trivial⟩

theorem a11706 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0292.g11706 ⟨a11705, a11701, trivial, trivial, trivial, a11695, trivial⟩

theorem a11707 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0292.g11707 ⟨a11706, a11692, trivial⟩

theorem a11708 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11708 ⟨trivial, a11707, trivial⟩

theorem a11709 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0292.g11709 ⟨trivial, trivial, trivial⟩

theorem a11710 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11710 ⟨trivial, a11709, trivial⟩

theorem a11711 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0292.g11711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11712 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0292.g11712 ⟨a11711, trivial, trivial⟩

theorem a11713 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0292.g11713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11714 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0292.g11714 ⟨a11713, a11712, trivial⟩

theorem a11715 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11715 ⟨trivial, a11714, trivial⟩

theorem a11716 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0292.g11716 ⟨trivial, trivial, trivial, trivial⟩

theorem a11717 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0292.g11717 ⟨trivial, trivial, a11716, trivial⟩

theorem a11718 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0292.g11718 ⟨trivial, a11717, trivial⟩

theorem a11719 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0292.g11719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11720 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block0293.g11720 ⟨a11719, a11718, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11721 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0293.g11721 ⟨a11720, a11715, a11710, trivial⟩

theorem a11722 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0293.g11722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11723 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0293.g11723 ⟨a11722, trivial, trivial, trivial, trivial⟩

theorem a11724 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11724 ⟨trivial, a11723, trivial⟩

theorem a11725 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0293.g11725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11726 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0293.g11726 ⟨a11725, a11724, trivial, trivial, trivial⟩

theorem a11727 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11727 ⟨trivial, a11726, trivial⟩

theorem a11728 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11728 ⟨trivial, a11727, trivial⟩

theorem a11729 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0293.g11729 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11730 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0293.g11730 ⟨a11729, trivial, trivial, trivial⟩

theorem a11731 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0293.g11731 ⟨trivial, trivial, trivial, trivial⟩

theorem a11732 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0293.g11732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11733 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0293.g11733 ⟨a11732, trivial, a11731, trivial⟩

theorem a11734 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11734 ⟨trivial, a11733, trivial⟩

theorem a11735 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0293.g11735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11736 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0293.g11736 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11737 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11737 ⟨trivial, a11736, trivial⟩

theorem a11738 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0293.g11738 ⟨trivial, a11737, trivial, trivial, trivial, trivial, a11735, trivial⟩

theorem a11739 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0293.g11739 ⟨a11738, a11734, a11730, trivial⟩

theorem a11740 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11740 ⟨trivial, a11739, trivial⟩

theorem a11741 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0293.g11741 ⟨trivial, trivial, trivial, trivial⟩

theorem a11742 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11742 ⟨trivial, a11741, trivial⟩

theorem a11743 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0293.g11743 ⟨trivial, a11742, trivial, trivial, trivial⟩

theorem a11744 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0293.g11744 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11745 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0293.g11745 ⟨a11744, trivial⟩

theorem a11746 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11746 ⟨trivial, a11745, trivial⟩

theorem a11747 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0293.g11747 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11748 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11748 ⟨trivial, a11747, trivial⟩

theorem a11749 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0293.g11749 ⟨trivial, a11748, trivial, trivial, trivial⟩

theorem a11750 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11750 ⟨trivial, a11749, trivial⟩

theorem a11751 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 18 Block0293.g11751 ⟨trivial, a11750, a11746, trivial, a11743, trivial⟩

theorem a11752 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0293.g11752 ⟨a11751, a11740, a11728, trivial, a11721, trivial⟩

theorem a11753 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0293.g11753 ⟨a11752, a11708, trivial, a11686, trivial⟩

theorem a11754 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0293.g11754 ⟨a11753, a11654, trivial⟩

theorem a11755 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0293.g11755 ⟨trivial, trivial, trivial, trivial⟩

theorem a11756 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11756 ⟨trivial, a11755, trivial⟩

theorem a11757 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0293.g11757 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11758 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0293.g11758 ⟨a11757, a11756, trivial⟩

theorem a11759 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0293.g11759 ⟨trivial, a11758, trivial⟩

theorem a11760 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0294.g11760 ⟨trivial, trivial, trivial, trivial⟩

theorem a11761 : GoodAt (mkPar 10 4) tab10 [5, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11761 ⟨trivial, a11760, trivial⟩

theorem a11762 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0294.g11762 ⟨trivial, a11761, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11763 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0294.g11763 ⟨a11762, a11759, trivial, trivial, trivial⟩

theorem a11764 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0294.g11764 ⟨a11763, trivial, trivial⟩

theorem a11765 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0294.g11765 ⟨trivial, trivial, trivial⟩

theorem a11766 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11766 ⟨trivial, a11765, trivial⟩

theorem a11767 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11767 ⟨trivial, a11766, trivial⟩

theorem a11768 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0294.g11768 ⟨trivial, trivial, trivial⟩

theorem a11769 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0294.g11769 ⟨trivial, trivial, a11768, trivial⟩

theorem a11770 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0294.g11770 ⟨trivial, trivial, trivial⟩

theorem a11771 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11771 ⟨trivial, a11770, trivial⟩

theorem a11772 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11772 ⟨trivial, a11771, trivial⟩

theorem a11773 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0294.g11773 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11774 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0294.g11774 ⟨trivial, trivial, trivial, trivial⟩

theorem a11775 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11775 ⟨trivial, a11774, trivial⟩

theorem a11776 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0294.g11776 ⟨trivial, a11775, trivial, trivial, trivial, trivial, trivial, a11773, trivial⟩

theorem a11777 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0294.g11777 ⟨a11776, a11772, trivial, trivial, trivial, a11769, trivial⟩

theorem a11778 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0294.g11778 ⟨a11777, a11767, trivial⟩

theorem a11779 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11779 ⟨trivial, a11778, trivial⟩

theorem a11780 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0294.g11780 ⟨trivial, trivial, trivial⟩

theorem a11781 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0294.g11781 ⟨a11780, trivial⟩

theorem a11782 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11782 ⟨trivial, a11781, trivial⟩

theorem a11783 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0294.g11783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11784 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0294.g11784 ⟨a11783, trivial, a11782, trivial⟩

theorem a11785 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0294.g11785 ⟨trivial, trivial, trivial⟩

theorem a11786 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11786 ⟨trivial, a11785, trivial⟩

theorem a11787 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0294.g11787 ⟨trivial, trivial, trivial⟩

theorem a11788 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0294.g11788 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11789 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0294.g11789 ⟨a11788, a11787, trivial⟩

theorem a11790 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11790 ⟨trivial, a11789, trivial⟩

theorem a11791 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0294.g11791 ⟨trivial, trivial, trivial, trivial⟩

theorem a11792 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11792 ⟨trivial, a11791, trivial⟩

theorem a11793 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0294.g11793 ⟨trivial, a11792, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11794 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0294.g11794 ⟨a11793, a11790, a11786, trivial⟩

theorem a11795 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11795 ⟨trivial, a11794, trivial⟩

theorem a11796 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0294.g11796 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11797 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0294.g11797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11798 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0294.g11798 ⟨trivial, a11797, trivial⟩

theorem a11799 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0294.g11799 ⟨trivial, a11798, trivial, trivial, trivial, trivial, trivial, a11796, trivial⟩

theorem a11800 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0295.g11800 ⟨a11799, a11795, trivial, trivial, trivial, trivial, a11784, trivial⟩

theorem a11801 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0295.g11801 ⟨a11800, a11779, a11764, trivial⟩

theorem a11802 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0295.g11802 ⟨trivial, trivial, trivial, trivial⟩

theorem a11803 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0295.g11803 ⟨a11802, trivial⟩

theorem a11804 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0295.g11804 ⟨trivial, trivial, trivial, trivial⟩

theorem a11805 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0295.g11805 ⟨trivial, a11804, trivial⟩

theorem a11806 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0295.g11806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11807 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0295.g11807 ⟨a11806, a11805, trivial, trivial, trivial⟩

theorem a11808 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0295.g11808 ⟨a11807, a11803, trivial⟩

theorem a11809 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0295.g11809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11810 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0295.g11810 ⟨a11809, trivial, trivial, trivial, trivial⟩

theorem a11811 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0295.g11811 ⟨a11810, trivial, trivial⟩

theorem a11812 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0295.g11812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11813 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0295.g11813 ⟨a11812, trivial, trivial, trivial⟩

theorem a11814 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0295.g11814 ⟨trivial, trivial, trivial, trivial⟩

theorem a11815 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0295.g11815 ⟨trivial, a11814, trivial⟩

theorem a11816 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0295.g11816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11817 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0295.g11817 ⟨a11816, a11815, trivial, trivial, trivial, a11813, trivial⟩

theorem a11818 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0295.g11818 ⟨a11817, a11811, trivial⟩

theorem a11819 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0295.g11819 ⟨trivial, a11818, trivial⟩

theorem a11820 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0295.g11820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11821 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0295.g11821 ⟨a11820, trivial, trivial, trivial⟩

theorem a11822 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0295.g11822 ⟨trivial, trivial, trivial, trivial⟩

theorem a11823 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0295.g11823 ⟨trivial, a11822, trivial⟩

theorem a11824 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0295.g11824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11825 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0295.g11825 ⟨a11824, a11823, trivial, trivial⟩

theorem a11826 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0295.g11826 ⟨trivial, a11825, trivial⟩

theorem a11827 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0295.g11827 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11828 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0295.g11828 ⟨trivial, a11827, trivial⟩

theorem a11829 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0295.g11829 ⟨trivial, a11828, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11830 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0295.g11830 ⟨a11829, a11826, trivial, trivial, trivial, a11821, trivial⟩

theorem a11831 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0295.g11831 ⟨a11830, a11819, a11808, trivial⟩

theorem a11832 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0295.g11832 ⟨trivial, trivial, trivial⟩

theorem a11833 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0295.g11833 ⟨a11832, a11831, trivial⟩

theorem a11834 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0295.g11834 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11835 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0295.g11835 ⟨a11834, trivial, trivial, trivial⟩

theorem a11836 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0295.g11836 ⟨trivial, trivial, trivial⟩

theorem a11837 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0295.g11837 ⟨trivial, a11836, trivial⟩

theorem a11838 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0295.g11838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11839 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0295.g11839 ⟨a11838, trivial, a11837, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
