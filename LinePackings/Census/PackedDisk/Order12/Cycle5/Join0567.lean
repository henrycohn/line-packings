module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2268
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2269
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2270
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2271
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0565
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0566

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a90720 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90720 ⟨trivial, trivial, trivial, trivial⟩

theorem a90721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2268.g90721 ⟨trivial, a90720, trivial⟩

theorem a90722 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2268.g90722 ⟨trivial, a90721, trivial⟩

theorem a90723 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2268.g90723 ⟨trivial, trivial, a90722, trivial⟩

theorem a90724 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2268.g90724 ⟨trivial, a90723, trivial⟩

theorem a90725 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2268.g90725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90726 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2268.g90726 ⟨a90725, a90724, trivial, a90719, trivial, trivial, trivial, trivial, a90716, trivial⟩

theorem a90727 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2268.g90727 ⟨a90726, a90715, a90705, a90696, trivial⟩

theorem a90728 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2268.g90728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90729 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90729 ⟨trivial, trivial, trivial, trivial⟩

theorem a90730 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90730 ⟨trivial, trivial, trivial, trivial⟩

theorem a90731 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2268.g90731 ⟨trivial, trivial, a90730, trivial⟩

theorem a90732 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90732 ⟨trivial, trivial, trivial, trivial⟩

theorem a90733 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2268.g90733 ⟨trivial, a90732, trivial⟩

theorem a90734 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2268.g90734 ⟨trivial, a90733, a90731, a90729, trivial⟩

theorem a90735 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90735 ⟨trivial, trivial, trivial, trivial⟩

theorem a90736 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2268.g90736 ⟨trivial, trivial, a90735, trivial⟩

theorem a90737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90737 ⟨trivial, trivial, trivial, trivial⟩

theorem a90738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2268.g90738 ⟨a90737, trivial⟩

theorem a90739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90739 ⟨trivial, trivial, trivial, trivial⟩

theorem a90740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2268.g90740 ⟨a90739, a90738, trivial⟩

theorem a90741 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2268.g90741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90742 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2268.g90742 ⟨trivial, trivial, trivial, a90741, trivial⟩

theorem a90743 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2268.g90743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90744 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2268.g90744 ⟨a90743, a90742, trivial⟩

theorem a90745 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2268.g90745 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2268.g90746 ⟨a90745, a90744, trivial⟩

theorem a90747 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2268.g90747 ⟨trivial, a90746, trivial⟩

theorem a90748 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90748 ⟨trivial, trivial, trivial, trivial⟩

theorem a90749 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2268.g90749 ⟨trivial, a90748, trivial⟩

theorem a90750 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2268.g90750 ⟨trivial, a90749, trivial, trivial, trivial, trivial, trivial⟩

theorem a90751 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2268.g90751 ⟨a90750, a90747, a90740, trivial⟩

theorem a90752 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2268.g90752 ⟨trivial, trivial, trivial⟩

theorem a90753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2268.g90753 ⟨trivial, a90752, trivial⟩

theorem a90754 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2268.g90754 ⟨trivial, trivial, a90753, trivial⟩

theorem a90755 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90755 ⟨trivial, trivial, trivial, trivial⟩

theorem a90756 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2268.g90756 ⟨trivial, trivial, trivial, trivial⟩

theorem a90757 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2268.g90757 ⟨trivial, trivial, a90756, trivial⟩

theorem a90758 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2268.g90758 ⟨trivial, a90757, trivial, trivial, trivial⟩

theorem a90759 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2268.g90759 ⟨a90758, a90755, trivial⟩

theorem a90760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2269.g90760 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90761 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2269.g90761 ⟨a90760, a90759, trivial⟩

theorem a90762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2269.g90762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90763 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90763 ⟨trivial, a90762, trivial⟩

theorem a90764 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2269.g90764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2269.g90765 ⟨a90764, a90763, trivial⟩

theorem a90766 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90766 ⟨trivial, a90765, trivial⟩

theorem a90767 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2269.g90767 ⟨trivial, trivial, trivial, trivial⟩

theorem a90768 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2269.g90768 ⟨trivial, trivial, trivial, trivial⟩

theorem a90769 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90769 ⟨trivial, a90768, trivial⟩

theorem a90770 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2269.g90770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90771 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2269.g90771 ⟨a90770, a90769, trivial, trivial, trivial, a90767, trivial⟩

theorem a90772 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2269.g90772 ⟨a90771, a90766, a90761, trivial⟩

theorem a90773 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90773 ⟨trivial, a90772, trivial⟩

theorem a90774 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2269.g90774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90775 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2269.g90775 ⟨trivial, trivial, trivial⟩

theorem a90776 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90776 ⟨trivial, a90775, trivial⟩

theorem a90777 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2269.g90777 ⟨trivial, a90776, trivial, trivial⟩

theorem a90778 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2269.g90778 ⟨trivial, trivial, trivial, trivial⟩

theorem a90779 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90779 ⟨trivial, a90778, trivial⟩

theorem a90780 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2269.g90780 ⟨trivial, a90779, trivial, a90777, trivial⟩

theorem a90781 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90781 ⟨trivial, a90780, trivial⟩

theorem a90782 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2269.g90782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90783 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2269.g90783 ⟨a90782, a90781, trivial, trivial, trivial, trivial, trivial, a90774, trivial⟩

theorem a90784 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2269.g90784 ⟨a90783, a90773, a90754, a90751, trivial⟩

theorem a90785 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2269.g90785 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90786 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90786 ⟨trivial, a90785, trivial⟩

theorem a90787 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2269.g90787 ⟨a90786, a90784, trivial⟩

theorem a90788 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2269.g90788 ⟨trivial, trivial, trivial, trivial⟩

theorem a90789 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2269.g90789 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90790 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2269.g90790 ⟨trivial, trivial, trivial, trivial⟩

theorem a90791 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90791 ⟨trivial, a90790, trivial⟩

theorem a90792 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2269.g90792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90793 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 4 Block2269.g90793 ⟨a90792, a90791, trivial, a90789, a90788, trivial⟩

theorem a90794 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2269.g90794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90795 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2269.g90795 ⟨trivial, trivial, trivial⟩

theorem a90796 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2269.g90796 ⟨trivial, a90795, trivial⟩

theorem a90797 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2269.g90797 ⟨trivial, a90796, trivial, trivial, trivial⟩

theorem a90798 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2269.g90798 ⟨trivial, trivial, trivial⟩

theorem a90799 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2269.g90799 ⟨trivial, trivial, trivial, a90798, trivial⟩

theorem a90800 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90800 ⟨trivial, a90799, trivial⟩

theorem a90801 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2270.g90801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90802 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2270.g90802 ⟨a90801, a90800, trivial, trivial, a90797, trivial⟩

theorem a90803 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90803 ⟨trivial, a90802, trivial⟩

theorem a90804 : GoodAt (mkPar 12 5) tab12 [0, 9, 9, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2270.g90804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90805 : GoodAt (mkPar 12 5) tab12 [9, 9, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2270.g90805 ⟨a90804, trivial⟩

theorem a90806 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 511 Block2270.g90806 ⟨a90805, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90807 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 190 Block2270.g90807 ⟨a90806, a90803, trivial, a90794, trivial, trivial, trivial, trivial, trivial, a90793, trivial⟩

theorem a90808 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2270.g90808 ⟨a90807, a90787, a90736, a90734, a90728, trivial, trivial, a90727, trivial⟩

theorem a90809 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2270.g90809 ⟨a90808, a90693, a90543, a90528, a90513, trivial⟩

theorem a90810 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2270.g90810 ⟨trivial, trivial, trivial, trivial⟩

theorem a90811 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90811 ⟨trivial, a90810, trivial⟩

theorem a90812 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90812 ⟨trivial, a90811, trivial⟩

theorem a90813 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2270.g90813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90814 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2270.g90814 ⟨a90813, a90812, trivial⟩

theorem a90815 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90815 ⟨trivial, a90814, trivial⟩

theorem a90816 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2270.g90816 ⟨trivial, trivial, trivial, trivial⟩

theorem a90817 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90817 ⟨trivial, a90816, trivial⟩

theorem a90818 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2270.g90818 ⟨trivial, a90817, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90819 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2270.g90819 ⟨a90818, a90815, trivial, trivial⟩

theorem a90820 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2270.g90820 ⟨trivial, trivial, trivial⟩

theorem a90821 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90821 ⟨trivial, a90820, trivial⟩

theorem a90822 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2270.g90822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90823 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2270.g90823 ⟨a90822, a90821, trivial, trivial⟩

theorem a90824 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90824 ⟨trivial, a90823, trivial⟩

theorem a90825 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2270.g90825 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90826 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2270.g90826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90827 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90827 ⟨trivial, a90826, trivial⟩

theorem a90828 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2270.g90828 ⟨trivial, a90827, trivial, trivial, trivial, trivial, trivial, a90825, trivial⟩

theorem a90829 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2270.g90829 ⟨a90828, a90824, trivial, trivial, a90819, trivial⟩

theorem a90830 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90830 ⟨trivial, a90829, trivial⟩

theorem a90831 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2270.g90831 ⟨a90830, a90809, trivial⟩

theorem a90832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2270.g90832 ⟨trivial, trivial, trivial⟩

theorem a90833 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2270.g90833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90834 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2270.g90834 ⟨trivial, trivial, trivial, trivial⟩

theorem a90835 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2270.g90835 ⟨trivial, trivial, a90834, trivial⟩

theorem a90836 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2270.g90836 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90837 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2270.g90837 ⟨trivial, trivial, trivial, trivial, a90836, trivial⟩

theorem a90838 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2270.g90838 ⟨a90837, trivial⟩

theorem a90839 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2270.g90839 ⟨trivial, a90838, trivial⟩

theorem a90840 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2271.g90840 ⟨trivial, a90839, trivial, trivial, trivial, trivial⟩

theorem a90841 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2271.g90841 ⟨a90840, a90835, a90833, trivial⟩

theorem a90842 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2271.g90842 ⟨trivial, trivial, trivial, trivial⟩

theorem a90843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2271.g90843 ⟨trivial, a90842, trivial, trivial, trivial⟩

theorem a90844 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2271.g90844 ⟨a90843, a90841, trivial⟩

theorem a90845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2271.g90845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2271.g90846 ⟨a90845, a90844, trivial⟩

theorem a90847 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2271.g90847 ⟨trivial, trivial, trivial⟩

theorem a90848 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2271.g90848 ⟨trivial, trivial, a90847, trivial⟩

theorem a90849 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2271.g90849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90850 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2271.g90850 ⟨a90849, trivial, trivial, trivial, a90848, trivial⟩

theorem a90851 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2271.g90851 ⟨a90850, a90846, trivial⟩

theorem a90852 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90852 ⟨trivial, a90851, trivial⟩

theorem a90853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2271.g90853 ⟨trivial, trivial, trivial, trivial⟩

theorem a90854 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90854 ⟨trivial, a90853, trivial⟩

theorem a90855 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90855 ⟨trivial, a90854, trivial⟩

theorem a90856 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90856 ⟨trivial, a90855, trivial⟩

theorem a90857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2271.g90857 ⟨trivial, trivial, trivial, trivial⟩

theorem a90858 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90858 ⟨trivial, a90857, trivial⟩

theorem a90859 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90859 ⟨trivial, a90858, trivial⟩

theorem a90860 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2271.g90860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90861 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90861 ⟨trivial, a90860, trivial⟩

theorem a90862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90862 ⟨trivial, a90861, trivial⟩

theorem a90863 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90863 ⟨trivial, a90862, trivial⟩

theorem a90864 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2271.g90864 ⟨trivial, a90863, a90859, trivial⟩

theorem a90865 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90865 ⟨trivial, a90864, trivial⟩

theorem a90866 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2271.g90866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90867 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2271.g90867 ⟨a90866, a90865, trivial, trivial, trivial, trivial, trivial, a90856, trivial⟩

theorem a90868 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2271.g90868 ⟨a90867, a90852, a90832, trivial⟩

theorem a90869 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2271.g90869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90870 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2271.g90870 ⟨trivial, trivial, trivial, trivial⟩

theorem a90871 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2271.g90871 ⟨trivial, trivial, trivial⟩

theorem a90872 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90872 ⟨trivial, a90871, trivial⟩

theorem a90873 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2271.g90873 ⟨trivial, a90872, trivial, a90870, trivial, trivial⟩

theorem a90874 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2271.g90874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90875 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2271.g90875 ⟨a90874, trivial, trivial⟩

theorem a90876 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2271.g90876 ⟨trivial, trivial, a90875, trivial⟩

theorem a90877 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2271.g90877 ⟨trivial, trivial, trivial, trivial⟩

theorem a90878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2271.g90878 ⟨a90877, trivial⟩

theorem a90879 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2271.g90879 ⟨trivial, a90878, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
