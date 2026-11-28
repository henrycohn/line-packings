module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0792
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0793
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0794
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0795
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0197

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a31680 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0792.g31680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31681 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0792.g31681 ⟨a31680, a31679, trivial, a31677, trivial⟩

theorem a31682 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31682 ⟨trivial, a31681, trivial⟩

theorem a31683 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31683 ⟨trivial, a31682, trivial⟩

theorem a31684 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0792.g31684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31685 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0792.g31685 ⟨a31684, trivial, trivial, trivial⟩

theorem a31686 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0792.g31686 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31687 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0792.g31687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31686, trivial⟩

theorem a31688 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0792.g31688 ⟨a31687, trivial, a31685, trivial⟩

theorem a31689 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31689 ⟨trivial, a31688, trivial⟩

theorem a31690 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0792.g31690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31691 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0792.g31691 ⟨trivial, trivial, trivial, trivial, a31690, trivial⟩

theorem a31692 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0792.g31692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31693 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31693 ⟨trivial, a31692, trivial⟩

theorem a31694 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31694 ⟨trivial, a31693, trivial⟩

theorem a31695 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0792.g31695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31696 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31696 ⟨trivial, a31695, trivial⟩

theorem a31697 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0792.g31697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31698 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0792.g31698 ⟨a31697, a31696, a31694, trivial, trivial, trivial, trivial, a31691, trivial⟩

theorem a31699 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0792.g31699 ⟨a31698, a31689, a31683, trivial, trivial, trivial, a31676, trivial⟩

theorem a31700 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0792.g31700 ⟨a31699, a31666, trivial, trivial⟩

theorem a31701 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0792.g31701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31702 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0792.g31702 ⟨a31701, trivial, trivial, trivial⟩

theorem a31703 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31703 ⟨trivial, a31702, trivial⟩

theorem a31704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0792.g31704 ⟨a31703, a31700, trivial⟩

theorem a31705 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0792.g31705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31706 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0792.g31706 ⟨a31705, trivial, trivial, trivial⟩

theorem a31707 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0792.g31707 ⟨trivial, trivial, trivial⟩

theorem a31708 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0792.g31708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31709 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0792.g31709 ⟨a31708, a31707, trivial, trivial⟩

theorem a31710 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0792.g31710 ⟨a31709, trivial⟩

theorem a31711 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0792.g31711 ⟨trivial, a31710, a31706, trivial⟩

theorem a31712 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0792.g31712 ⟨a31711, a31704, trivial⟩

theorem a31713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0792.g31713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31714 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31714 ⟨trivial, a31713, trivial⟩

theorem a31715 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0792.g31715 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31716 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0792.g31716 ⟨trivial, a31715, trivial⟩

theorem a31717 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0792.g31717 ⟨trivial, a31716, trivial, trivial⟩

theorem a31718 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0792.g31718 ⟨trivial, trivial, trivial, a31717, trivial⟩

theorem a31719 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0792.g31719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31720 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0793.g31720 ⟨trivial, a31719, trivial⟩

theorem a31721 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0793.g31721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31722 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0793.g31722 ⟨trivial, trivial, trivial, trivial⟩

theorem a31723 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0793.g31723 ⟨trivial, trivial, trivial, a31722, trivial⟩

theorem a31724 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0793.g31724 ⟨trivial, a31723, trivial⟩

theorem a31725 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0793.g31725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31726 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0793.g31726 ⟨a31725, a31724, a31721, a31720, trivial, trivial, trivial, a31718, trivial⟩

theorem a31727 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0793.g31727 ⟨a31726, trivial, a31714, trivial, trivial⟩

theorem a31728 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0793.g31728 ⟨trivial, trivial, trivial⟩

theorem a31729 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0793.g31729 ⟨trivial, trivial, trivial, trivial⟩

theorem a31730 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0793.g31730 ⟨trivial, trivial, a31729, trivial⟩

theorem a31731 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0793.g31731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31732 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0793.g31732 ⟨a31731, trivial, trivial, trivial⟩

theorem a31733 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0793.g31733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31734 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0793.g31734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31733, trivial⟩

theorem a31735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0793.g31735 ⟨a31734, trivial, a31732, trivial⟩

theorem a31736 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0793.g31736 ⟨trivial, a31735, trivial⟩

theorem a31737 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0793.g31737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31738 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0793.g31738 ⟨trivial, trivial, trivial, trivial⟩

theorem a31739 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0793.g31739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31740 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0793.g31740 ⟨trivial, a31739, trivial⟩

theorem a31741 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0793.g31741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31742 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0793.g31742 ⟨a31741, a31740, trivial, a31738, trivial, trivial, trivial, a31737, trivial⟩

theorem a31743 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0793.g31743 ⟨a31742, a31736, a31730, trivial, trivial⟩

theorem a31744 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0793.g31744 ⟨trivial, a31743, trivial⟩

theorem a31745 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0793.g31745 ⟨trivial, trivial, trivial, trivial⟩

theorem a31746 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0793.g31746 ⟨a31745, a31744, trivial⟩

theorem a31747 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0793.g31747 ⟨trivial, trivial, trivial⟩

theorem a31748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0793.g31748 ⟨trivial, a31747, trivial, trivial, trivial⟩

theorem a31749 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0793.g31749 ⟨trivial, trivial, a31748, trivial⟩

theorem a31750 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0793.g31750 ⟨trivial, trivial, trivial, trivial⟩

theorem a31751 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0793.g31751 ⟨trivial, trivial, trivial, a31750, trivial⟩

theorem a31752 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0793.g31752 ⟨trivial, trivial, trivial, trivial⟩

theorem a31753 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0793.g31753 ⟨trivial, trivial, trivial, trivial⟩

theorem a31754 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0793.g31754 ⟨trivial, a31753, trivial⟩

theorem a31755 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0793.g31755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31756 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0793.g31756 ⟨a31755, a31754, trivial, a31752, trivial, trivial, trivial, a31751, trivial⟩

theorem a31757 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0793.g31757 ⟨a31756, a31749, trivial, trivial⟩

theorem a31758 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0793.g31758 ⟨a31757, trivial⟩

theorem a31759 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0793.g31759 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31760 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31760 ⟨trivial, a31759, trivial⟩

theorem a31761 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0794.g31761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31762 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0794.g31762 ⟨a31761, a31760, trivial, trivial, trivial, trivial⟩

theorem a31763 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0794.g31763 ⟨trivial, trivial, trivial⟩

theorem a31764 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0794.g31764 ⟨trivial, a31763, trivial, trivial, trivial, trivial⟩

theorem a31765 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31765 ⟨trivial, a31764, trivial⟩

theorem a31766 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31766 ⟨trivial, a31765, trivial⟩

theorem a31767 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0794.g31767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31768 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0794.g31768 ⟨a31767, trivial⟩

theorem a31769 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 318 Block0794.g31769 ⟨trivial, a31768, a31766, trivial, trivial, trivial, trivial, trivial, a31762, trivial⟩

theorem a31770 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0794.g31770 ⟨a31769, a31758, a31746, a31728, trivial, trivial, a31727, trivial⟩

theorem a31771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0794.g31771 ⟨a31770, a31712, trivial, trivial⟩

theorem a31772 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0794.g31772 ⟨trivial, trivial, trivial, trivial⟩

theorem a31773 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31773 ⟨trivial, a31772, trivial⟩

theorem a31774 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31774 ⟨trivial, a31773, trivial⟩

theorem a31775 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0794.g31775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31776 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0794.g31776 ⟨a31775, a31774, trivial, trivial⟩

theorem a31777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0794.g31777 ⟨a31776, trivial⟩

theorem a31778 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31778 ⟨trivial, a31777, trivial⟩

theorem a31779 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0794.g31779 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31780 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0794.g31780 ⟨a31779, trivial⟩

theorem a31781 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31781 ⟨trivial, a31780, trivial⟩

theorem a31782 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0794.g31782 ⟨trivial, a31781, trivial, trivial, trivial, trivial, trivial⟩

theorem a31783 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0794.g31783 ⟨a31782, a31778, trivial, trivial⟩

theorem a31784 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31784 ⟨trivial, a31783, trivial⟩

theorem a31785 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0794.g31785 ⟨a31784, a31771, trivial⟩

theorem a31786 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0794.g31786 ⟨trivial, trivial, trivial⟩

theorem a31787 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0794.g31787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31788 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0794.g31788 ⟨a31787, a31786, trivial, trivial⟩

theorem a31789 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0794.g31789 ⟨trivial, trivial, trivial, trivial⟩

theorem a31790 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31790 ⟨trivial, a31789, trivial⟩

theorem a31791 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31791 ⟨trivial, a31790, trivial⟩

theorem a31792 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0794.g31792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0794.g31793 ⟨a31792, a31791, trivial, trivial⟩

theorem a31794 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31794 ⟨trivial, a31793, trivial⟩

theorem a31795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0794.g31795 ⟨trivial, a31794, trivial, a31788, trivial⟩

theorem a31796 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0794.g31796 ⟨trivial, trivial, trivial, trivial⟩

theorem a31797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31797 ⟨trivial, a31796, trivial⟩

theorem a31798 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0794.g31798 ⟨trivial, a31797, trivial⟩

theorem a31799 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0794.g31799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31800 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0795.g31800 ⟨a31799, a31798, trivial, trivial⟩

theorem a31801 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0795.g31801 ⟨trivial, a31800, trivial⟩

theorem a31802 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0795.g31802 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31803 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0795.g31803 ⟨a31802, a31801, trivial, a31795, trivial⟩

theorem a31804 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0795.g31804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31805 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0795.g31805 ⟨a31804, trivial, trivial, trivial⟩

theorem a31806 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0795.g31806 ⟨trivial, trivial, trivial, trivial⟩

theorem a31807 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0795.g31807 ⟨trivial, a31806, trivial⟩

theorem a31808 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0795.g31808 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31809 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0795.g31809 ⟨a31808, a31807, trivial, trivial, a31805, trivial⟩

theorem a31810 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0795.g31810 ⟨trivial, trivial, trivial, trivial⟩

theorem a31811 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0795.g31811 ⟨trivial, trivial, trivial, trivial, trivial, a31810, trivial⟩

theorem a31812 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0795.g31812 ⟨a31811, a31809, trivial⟩

theorem a31813 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0795.g31813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31814 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0795.g31814 ⟨trivial, a31813, trivial⟩

theorem a31815 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0795.g31815 ⟨trivial, a31814, trivial, trivial⟩

theorem a31816 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0795.g31816 ⟨trivial, trivial, trivial, trivial⟩

theorem a31817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0795.g31817 ⟨trivial, trivial, trivial, a31816, trivial⟩

theorem a31818 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0795.g31818 ⟨trivial, a31817, trivial⟩

theorem a31819 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0795.g31819 ⟨trivial, trivial, trivial, trivial⟩

theorem a31820 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0795.g31820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31819, trivial⟩

theorem a31821 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0795.g31821 ⟨a31820, trivial, a31818, a31815, trivial⟩

theorem a31822 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0795.g31822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31823 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0795.g31823 ⟨trivial, trivial, trivial, trivial, a31822, trivial⟩

theorem a31824 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0795.g31824 ⟨trivial, trivial, a31823, trivial⟩

theorem a31825 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0795.g31825 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31826 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0795.g31826 ⟨trivial, trivial, trivial, trivial⟩

theorem a31827 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0795.g31827 ⟨trivial, a31826, trivial⟩

theorem a31828 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0795.g31828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31829 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1022 Block0795.g31829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a31828, trivial⟩

theorem a31830 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0795.g31830 ⟨a31829, a31827, a31825, a31824, trivial, trivial, trivial, a31821, trivial⟩

theorem a31831 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0795.g31831 ⟨a31830, a31812, trivial, trivial⟩

theorem a31832 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0795.g31832 ⟨trivial, trivial, trivial, trivial⟩

theorem a31833 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0795.g31833 ⟨trivial, a31832, trivial⟩

theorem a31834 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0795.g31834 ⟨a31833, a31831, trivial⟩

theorem a31835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0795.g31835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31836 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0795.g31836 ⟨trivial, a31835, trivial⟩

theorem a31837 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0795.g31837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31838 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0795.g31838 ⟨a31837, trivial, a31836, trivial, trivial⟩

theorem a31839 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0795.g31839 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
