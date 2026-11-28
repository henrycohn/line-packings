module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1268
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1269
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1270
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1271
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0304
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0308
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0310
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0313
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0314
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0315
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0316

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a50720 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1268.g50720 ⟨trivial, a50719, trivial⟩

theorem a50721 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1268.g50721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50722 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1268.g50722 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50723 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1268.g50723 ⟨a50722, trivial⟩

theorem a50724 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1268.g50724 ⟨a50723, trivial, trivial, trivial, trivial, a50721, trivial⟩

theorem a50725 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1268.g50725 ⟨a50724, trivial⟩

theorem a50726 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 127 Block1268.g50726 ⟨a50725, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50727 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 30 Block1268.g50727 ⟨a50726, a50720, a50702, a50697, trivial, trivial, trivial, trivial, a50690, trivial⟩

theorem a50728 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 14 Block1268.g50728 ⟨a50727, a50683, a50610, a50604, a50599, trivial, trivial, trivial, a50584, trivial⟩

theorem a50729 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1268.g50729 ⟨a50728, a50555, a50377, a50357, trivial, trivial, trivial, a50349, trivial⟩

theorem a50730 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1268.g50730 ⟨a50729, a50207, a49746, trivial, trivial, a49714, trivial⟩

theorem a50731 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1268.g50731 ⟨a50730, a49354, a48717, trivial⟩

theorem a50732 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1268.g50732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50733 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1268.g50733 ⟨a50732, trivial, trivial, trivial, trivial⟩

theorem a50734 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1268.g50734 ⟨trivial, a50733, trivial⟩

theorem a50735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1268.g50735 ⟨trivial, a50734, trivial, trivial⟩

theorem a50736 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1268.g50736 ⟨trivial, a50735, trivial⟩

theorem a50737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1268.g50737 ⟨a50736, trivial⟩

theorem a50738 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1268.g50738 ⟨trivial, trivial, trivial⟩

theorem a50739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1268.g50739 ⟨a50738, trivial⟩

theorem a50740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1268.g50740 ⟨a50739, a50737, trivial⟩

theorem a50741 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1268.g50741 ⟨a50740, trivial⟩

theorem a50742 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1268.g50742 ⟨a50741, trivial⟩

theorem a50743 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1268.g50743 ⟨trivial, trivial, trivial, trivial⟩

theorem a50744 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1268.g50744 ⟨trivial, a50743, trivial⟩

theorem a50745 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1268.g50745 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50746 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1268.g50746 ⟨a50745, trivial⟩

theorem a50747 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1268.g50747 ⟨trivial, a50746, trivial, trivial, trivial, trivial⟩

theorem a50748 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1268.g50748 ⟨a50747, a50744, trivial, trivial, trivial⟩

theorem a50749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1268.g50749 ⟨a50748, trivial, trivial⟩

theorem a50750 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1268.g50750 ⟨a50749, a50742, trivial⟩

theorem a50751 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1268.g50751 ⟨trivial, trivial, trivial⟩

theorem a50752 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1268.g50752 ⟨trivial, a50751, trivial⟩

theorem a50753 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1268.g50753 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50754 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1268.g50754 ⟨a50753, a50752, trivial⟩

theorem a50755 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1268.g50755 ⟨trivial, trivial, trivial⟩

theorem a50756 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1268.g50756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50757 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1268.g50757 ⟨a50756, a50755, trivial⟩

theorem a50758 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1268.g50758 ⟨trivial, a50757, trivial⟩

theorem a50759 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1268.g50759 ⟨trivial, trivial, trivial, trivial⟩

theorem a50760 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1269.g50760 ⟨trivial, trivial, trivial, trivial⟩

theorem a50761 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1269.g50761 ⟨trivial, trivial, trivial⟩

theorem a50762 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1269.g50762 ⟨trivial, a50761, a50760, trivial⟩

theorem a50763 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1269.g50763 ⟨trivial, a50762, trivial⟩

theorem a50764 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1269.g50764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50765 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1269.g50765 ⟨a50764, a50763, trivial, trivial, trivial, a50759, trivial⟩

theorem a50766 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1269.g50766 ⟨a50765, a50758, trivial, trivial, a50754, trivial⟩

theorem a50767 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1269.g50767 ⟨a50766, a50750, trivial⟩

theorem a50768 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1269.g50768 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50769 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1269.g50769 ⟨a50768, trivial, trivial, trivial, trivial⟩

theorem a50770 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1269.g50770 ⟨a50769, trivial, trivial⟩

theorem a50771 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1269.g50771 ⟨a50770, trivial, trivial⟩

theorem a50772 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1269.g50772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50773 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1269.g50773 ⟨a50772, trivial, trivial, trivial, trivial, trivial⟩

theorem a50774 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1269.g50774 ⟨a50773, trivial, trivial, trivial, trivial⟩

theorem a50775 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1269.g50775 ⟨a50774, a50771, trivial⟩

theorem a50776 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1269.g50776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1269.g50777 ⟨a50776, trivial, trivial, trivial⟩

theorem a50778 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1269.g50778 ⟨trivial, trivial, trivial⟩

theorem a50779 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1269.g50779 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50780 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1269.g50780 ⟨a50779, a50778, trivial⟩

theorem a50781 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1269.g50781 ⟨trivial, a50780, trivial⟩

theorem a50782 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1269.g50782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50783 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1269.g50783 ⟨trivial, trivial, trivial, trivial⟩

theorem a50784 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1269.g50784 ⟨trivial, a50783, trivial⟩

theorem a50785 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1269.g50785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50786 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1269.g50786 ⟨a50785, a50784, trivial, trivial, trivial, trivial, a50782, trivial⟩

theorem a50787 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1269.g50787 ⟨a50786, a50781, trivial, trivial, a50777, trivial⟩

theorem a50788 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1269.g50788 ⟨a50787, a50775, trivial⟩

theorem a50789 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1269.g50789 ⟨trivial, trivial, trivial⟩

theorem a50790 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1269.g50790 ⟨trivial, a50789, trivial⟩

theorem a50791 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1269.g50791 ⟨a50790, a50788, trivial⟩

theorem a50792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1269.g50792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50793 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1269.g50793 ⟨a50792, trivial, trivial⟩

theorem a50794 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1269.g50794 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1269.g50795 ⟨a50794, trivial, trivial⟩

theorem a50796 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1269.g50796 ⟨trivial, a50795, trivial⟩

theorem a50797 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1269.g50797 ⟨trivial, trivial, trivial⟩

theorem a50798 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1269.g50798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50799 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1269.g50799 ⟨a50798, a50797, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50800 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1270.g50800 ⟨a50799, a50796, a50793, trivial⟩

theorem a50801 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1270.g50801 ⟨trivial, trivial, trivial, trivial⟩

theorem a50802 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1270.g50802 ⟨a50801, trivial, trivial⟩

theorem a50803 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1270.g50803 ⟨trivial, trivial, trivial⟩

theorem a50804 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1270.g50804 ⟨trivial, a50803, trivial, trivial, trivial, trivial⟩

theorem a50805 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1270.g50805 ⟨a50804, a50802, trivial⟩

theorem a50806 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1270.g50806 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1270.g50807 ⟨a50806, trivial, trivial⟩

theorem a50808 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1270.g50808 ⟨trivial, a50807, trivial⟩

theorem a50809 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1270.g50809 ⟨trivial, trivial, trivial, trivial⟩

theorem a50810 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1270.g50810 ⟨trivial, trivial, trivial, trivial⟩

theorem a50811 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1270.g50811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50812 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1270.g50812 ⟨a50811, trivial, a50810, trivial⟩

theorem a50813 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1270.g50813 ⟨trivial, a50812, trivial⟩

theorem a50814 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1270.g50814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50815 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1270.g50815 ⟨a50814, a50813, trivial, trivial, trivial, a50809, trivial⟩

theorem a50816 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1270.g50816 ⟨a50815, a50808, a50805, trivial⟩

theorem a50817 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1270.g50817 ⟨trivial, a50816, trivial⟩

theorem a50818 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1270.g50818 ⟨trivial, trivial, trivial, trivial⟩

theorem a50819 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1270.g50819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50820 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1270.g50820 ⟨a50819, trivial, trivial, a50818, trivial⟩

theorem a50821 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1270.g50821 ⟨trivial, trivial, trivial, trivial⟩

theorem a50822 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1270.g50822 ⟨trivial, trivial, trivial, trivial⟩

theorem a50823 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1270.g50823 ⟨trivial, a50822, trivial⟩

theorem a50824 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1270.g50824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50825 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1270.g50825 ⟨a50824, a50823, trivial, a50821, trivial⟩

theorem a50826 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1270.g50826 ⟨trivial, a50825, trivial⟩

theorem a50827 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1270.g50827 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50828 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1270.g50828 ⟨trivial, a50827, trivial⟩

theorem a50829 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1270.g50829 ⟨trivial, a50828, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50830 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1270.g50830 ⟨a50829, a50826, trivial, trivial, trivial, trivial, trivial, a50820, trivial⟩

theorem a50831 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1270.g50831 ⟨a50830, a50817, trivial, trivial, trivial, a50800, trivial⟩

theorem a50832 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1270.g50832 ⟨a50831, a50791, a50767, trivial⟩

theorem a50833 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1270.g50833 ⟨trivial, trivial, trivial⟩

theorem a50834 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1270.g50834 ⟨trivial, trivial, trivial⟩

theorem a50835 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1270.g50835 ⟨trivial, a50834, trivial⟩

theorem a50836 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1270.g50836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50837 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1270.g50837 ⟨a50836, a50835, a50833, trivial⟩

theorem a50838 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1270.g50838 ⟨trivial, a50837, trivial⟩

theorem a50839 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1270.g50839 ⟨a50838, a50832, trivial⟩

theorem a50840 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1271.g50840 ⟨a50839, a50731, trivial⟩

theorem a50841 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1271.g50841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50842 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50842 ⟨trivial, a50841, trivial⟩

theorem a50843 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50843 ⟨trivial, a50842, trivial⟩

theorem a50844 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1271.g50844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50845 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1271.g50845 ⟨a50844, a50843, trivial, trivial, trivial, trivial⟩

theorem a50846 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50846 ⟨trivial, a50845, trivial⟩

theorem a50847 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1271.g50847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50848 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50848 ⟨trivial, a50847, trivial⟩

theorem a50849 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1271.g50849 ⟨trivial, a50848, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50850 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1271.g50850 ⟨a50849, a50846, trivial, trivial⟩

theorem a50851 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1271.g50851 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50852 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50852 ⟨trivial, a50851, trivial⟩

theorem a50853 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1271.g50853 ⟨trivial, a50852, trivial, trivial, trivial⟩

theorem a50854 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1271.g50854 ⟨a50853, a50850, trivial⟩

theorem a50855 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1271.g50855 ⟨a50854, trivial⟩

theorem a50856 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1271.g50856 ⟨trivial, trivial, trivial⟩

theorem a50857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1271.g50857 ⟨trivial, a50856, trivial, trivial, trivial, trivial⟩

theorem a50858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50858 ⟨trivial, a50857, trivial⟩

theorem a50859 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1271.g50859 ⟨trivial, a50858, trivial, trivial⟩

theorem a50860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50860 ⟨trivial, a50859, trivial⟩

theorem a50861 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1271.g50861 ⟨a50860, trivial⟩

theorem a50862 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1271.g50862 ⟨a50861, a50855, trivial⟩

theorem a50863 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1271.g50863 ⟨a50862, trivial⟩

theorem a50864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1271.g50864 ⟨a50863, trivial⟩

theorem a50865 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1271.g50865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50866 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1271.g50866 ⟨a50865, trivial, trivial, trivial⟩

theorem a50867 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1271.g50867 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50868 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1271.g50868 ⟨trivial, trivial, a50867, trivial⟩

theorem a50869 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1271.g50869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50870 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50870 ⟨trivial, a50869, trivial⟩

theorem a50871 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50871 ⟨trivial, a50870, trivial⟩

theorem a50872 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1271.g50872 ⟨trivial, a50871, trivial, trivial, trivial, trivial, trivial, a50868, trivial⟩

theorem a50873 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block1271.g50873 ⟨a50872, trivial, a50866, trivial, trivial⟩

theorem a50874 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50874 ⟨trivial, a50873, trivial⟩

theorem a50875 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1271.g50875 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50876 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50876 ⟨trivial, a50875, trivial⟩

theorem a50877 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50877 ⟨trivial, a50876, trivial⟩

theorem a50878 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1271.g50878 ⟨trivial, a50877, trivial, trivial, trivial, trivial⟩

theorem a50879 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1271.g50879 ⟨trivial, a50878, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
