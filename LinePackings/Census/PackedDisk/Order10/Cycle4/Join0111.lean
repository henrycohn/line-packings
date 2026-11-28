module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0444
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0445
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0446
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0447
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0110

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a17760 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0444.g17760 ⟨trivial, a17759, a17757, trivial⟩

theorem a17761 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17761 ⟨trivial, a17760, trivial⟩

theorem a17762 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0444.g17762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17763 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0444.g17763 ⟨a17762, a17761, trivial, trivial, trivial, trivial, trivial, a17753, trivial⟩

theorem a17764 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0444.g17764 ⟨a17763, a17749, a17734, trivial, trivial, a17730, trivial⟩

theorem a17765 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0444.g17765 ⟨a17764, a17719, trivial⟩

theorem a17766 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0444.g17766 ⟨trivial, trivial, trivial⟩

theorem a17767 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17767 ⟨trivial, a17766, trivial⟩

theorem a17768 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0444.g17768 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17769 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0444.g17769 ⟨a17768, a17767, trivial, trivial, trivial⟩

theorem a17770 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0444.g17770 ⟨a17769, trivial, trivial⟩

theorem a17771 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0444.g17771 ⟨trivial, trivial, trivial⟩

theorem a17772 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17772 ⟨trivial, a17771, trivial⟩

theorem a17773 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0444.g17773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17774 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0444.g17774 ⟨a17773, a17772, trivial, trivial, trivial⟩

theorem a17775 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17775 ⟨trivial, a17774, trivial⟩

theorem a17776 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0444.g17776 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17777 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17777 ⟨trivial, a17776, trivial⟩

theorem a17778 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0444.g17778 ⟨trivial, a17777, trivial, trivial, trivial, trivial, trivial⟩

theorem a17779 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0444.g17779 ⟨a17778, a17775, trivial, trivial, trivial⟩

theorem a17780 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0444.g17780 ⟨a17779, a17770, trivial⟩

theorem a17781 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0444.g17781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17782 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0444.g17782 ⟨a17781, trivial, trivial, trivial⟩

theorem a17783 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0444.g17783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17784 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0444.g17784 ⟨trivial, trivial, trivial, trivial, trivial, a17783, trivial⟩

theorem a17785 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0444.g17785 ⟨a17784, trivial, a17782, trivial⟩

theorem a17786 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0444.g17786 ⟨trivial, trivial, trivial⟩

theorem a17787 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17787 ⟨trivial, a17786, trivial⟩

theorem a17788 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0444.g17788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17789 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0444.g17789 ⟨a17788, a17787, trivial, trivial, trivial⟩

theorem a17790 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0444.g17790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17791 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0444.g17791 ⟨a17790, trivial, trivial, trivial, trivial⟩

theorem a17792 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17792 ⟨trivial, a17791, trivial⟩

theorem a17793 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0444.g17793 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17794 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0444.g17794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17793, trivial⟩

theorem a17795 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0444.g17795 ⟨a17794, a17792, a17789, trivial⟩

theorem a17796 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17796 ⟨trivial, a17795, trivial⟩

theorem a17797 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0444.g17797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17798 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0444.g17798 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17799 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0444.g17799 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17800 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17800 ⟨trivial, a17799, trivial⟩

theorem a17801 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0445.g17801 ⟨trivial, a17800, trivial, a17798, trivial⟩

theorem a17802 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17802 ⟨trivial, a17801, trivial⟩

theorem a17803 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0445.g17803 ⟨trivial, a17802, trivial, trivial, trivial, trivial, a17797, trivial⟩

theorem a17804 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0445.g17804 ⟨a17803, a17796, trivial, trivial, trivial, a17785, trivial⟩

theorem a17805 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0445.g17805 ⟨a17804, a17780, trivial⟩

theorem a17806 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0445.g17806 ⟨trivial, trivial, trivial⟩

theorem a17807 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17807 ⟨trivial, a17806, trivial⟩

theorem a17808 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0445.g17808 ⟨a17807, a17805, trivial⟩

theorem a17809 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0445.g17809 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17810 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0445.g17810 ⟨a17809, trivial, trivial⟩

theorem a17811 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0445.g17811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17812 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0445.g17812 ⟨a17811, a17810, trivial⟩

theorem a17813 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0445.g17813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17814 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0445.g17814 ⟨trivial, trivial, a17813, trivial⟩

theorem a17815 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0445.g17815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17814, trivial⟩

theorem a17816 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0445.g17816 ⟨a17815, trivial, trivial, trivial⟩

theorem a17817 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0445.g17817 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17818 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0445.g17818 ⟨trivial, trivial, trivial, trivial, trivial, a17817, trivial⟩

theorem a17819 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0445.g17819 ⟨a17818, a17816, trivial⟩

theorem a17820 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17820 ⟨trivial, a17819, trivial⟩

theorem a17821 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17821 ⟨trivial, trivial, trivial, trivial⟩

theorem a17822 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0445.g17822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17823 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0445.g17823 ⟨trivial, trivial, a17822, trivial⟩

theorem a17824 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17824 ⟨trivial, a17823, trivial⟩

theorem a17825 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0445.g17825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17826 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0445.g17826 ⟨a17825, a17824, trivial, trivial, trivial, trivial, a17821, trivial⟩

theorem a17827 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0445.g17827 ⟨a17826, a17820, a17812, trivial⟩

theorem a17828 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17828 ⟨trivial, trivial, trivial, trivial⟩

theorem a17829 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17829 ⟨trivial, a17828, trivial⟩

theorem a17830 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0445.g17830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17831 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0445.g17831 ⟨a17830, a17829, trivial, trivial, trivial⟩

theorem a17832 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0445.g17832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17833 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0445.g17833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17834 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0445.g17834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17835 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0445.g17835 ⟨a17834, trivial, trivial, a17833, trivial⟩

theorem a17836 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17836 ⟨trivial, a17835, trivial⟩

theorem a17837 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0445.g17837 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17838 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0445.g17838 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17839 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17839 ⟨trivial, a17838, trivial⟩

theorem a17840 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0446.g17840 ⟨trivial, a17839, trivial, trivial, trivial, trivial, a17837, trivial⟩

theorem a17841 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0446.g17841 ⟨a17840, a17836, trivial, a17832, trivial⟩

theorem a17842 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17842 ⟨trivial, a17841, trivial⟩

theorem a17843 : GoodAt (mkPar 10 4) tab10 [2, 2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0446.g17843 ⟨trivial, trivial, trivial, trivial⟩

theorem a17844 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0446.g17844 ⟨a17843, a17842, a17831, trivial⟩

theorem a17845 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0446.g17845 ⟨trivial, trivial, trivial, trivial⟩

theorem a17846 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0446.g17846 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17847 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17847 ⟨trivial, a17846, trivial⟩

theorem a17848 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0446.g17848 ⟨trivial, a17847, trivial, trivial, trivial, trivial⟩

theorem a17849 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0446.g17849 ⟨a17848, trivial, a17845, trivial⟩

theorem a17850 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0446.g17850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17851 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0446.g17851 ⟨a17850, trivial, trivial, trivial, trivial⟩

theorem a17852 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0446.g17852 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17853 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0446.g17853 ⟨trivial, trivial, trivial⟩

theorem a17854 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0446.g17854 ⟨trivial, a17853, trivial, trivial, trivial, trivial, a17852, trivial⟩

theorem a17855 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0446.g17855 ⟨a17854, trivial, a17851, trivial⟩

theorem a17856 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17856 ⟨trivial, a17855, trivial⟩

theorem a17857 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0446.g17857 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17858 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0446.g17858 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17859 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0446.g17859 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17860 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17860 ⟨trivial, a17859, trivial⟩

theorem a17861 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0446.g17861 ⟨trivial, a17860, trivial, a17858, trivial⟩

theorem a17862 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17862 ⟨trivial, a17861, trivial⟩

theorem a17863 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0446.g17863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17864 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0446.g17864 ⟨a17863, a17862, trivial, trivial, trivial, trivial, a17857, trivial⟩

theorem a17865 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0446.g17865 ⟨a17864, a17856, a17849, trivial⟩

theorem a17866 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17866 ⟨trivial, a17865, trivial⟩

theorem a17867 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0446.g17867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17868 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0446.g17868 ⟨trivial, trivial, a17867, trivial⟩

theorem a17869 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17869 ⟨trivial, a17868, trivial⟩

theorem a17870 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0446.g17870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17871 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0446.g17871 ⟨a17870, a17869, trivial, trivial, trivial⟩

theorem a17872 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0446.g17872 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17873 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 2, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0446.g17873 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17874 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17874 ⟨trivial, a17873, trivial⟩

theorem a17875 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0446.g17875 ⟨trivial, a17874, trivial, trivial, trivial, trivial⟩

theorem a17876 : GoodAt (mkPar 10 4) tab10 [1, 2, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0446.g17876 ⟨a17875, trivial⟩

theorem a17877 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0446.g17877 ⟨trivial, a17876, a17872, trivial⟩

theorem a17878 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0446.g17878 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17879 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0446.g17879 ⟨trivial, trivial, trivial, a17878, trivial⟩

theorem a17880 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17880 ⟨trivial, a17879, trivial⟩

theorem a17881 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0447.g17881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17882 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0447.g17882 ⟨a17881, a17880, trivial, trivial, trivial⟩

theorem a17883 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17883 ⟨trivial, a17882, trivial⟩

theorem a17884 : GoodAt (mkPar 10 4) tab10 [4, 4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0447.g17884 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17885 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0447.g17885 ⟨a17884, a17883, a17877, trivial, a17871, trivial⟩

theorem a17886 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0447.g17886 ⟨a17885, a17866, a17844, trivial, a17827, trivial⟩

theorem a17887 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0447.g17887 ⟨a17886, a17808, trivial, a17765, trivial⟩

theorem a17888 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17888 ⟨a17887, a17702, trivial⟩

theorem a17889 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17889 ⟨trivial, trivial, trivial, trivial⟩

theorem a17890 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0447.g17890 ⟨trivial, trivial, trivial⟩

theorem a17891 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0447.g17891 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17892 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0447.g17892 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17893 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0447.g17893 ⟨a17892, trivial, trivial, trivial, a17891, trivial⟩

theorem a17894 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0447.g17894 ⟨a17893, a17890, a17889, trivial⟩

theorem a17895 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17895 ⟨trivial, a17894, trivial⟩

theorem a17896 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17896 ⟨trivial, trivial, trivial, trivial⟩

theorem a17897 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17897 ⟨a17896, a17895, trivial⟩

theorem a17898 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0447.g17898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17899 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0447.g17899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17900 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17900 ⟨trivial, a17899, trivial⟩

theorem a17901 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0447.g17901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17902 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0447.g17902 ⟨a17901, a17900, a17898, trivial⟩

theorem a17903 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0447.g17903 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17904 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0447.g17904 ⟨trivial, trivial, trivial, trivial, a17903, trivial⟩

theorem a17905 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17905 ⟨a17904, a17902, trivial⟩

theorem a17906 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0447.g17906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17907 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0447.g17907 ⟨a17906, trivial, trivial, trivial, trivial⟩

theorem a17908 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0447.g17908 ⟨a17907, trivial⟩

theorem a17909 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17909 ⟨trivial, a17908, trivial⟩

theorem a17910 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0447.g17910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17911 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0447.g17911 ⟨a17910, trivial, trivial, trivial⟩

theorem a17912 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0447.g17912 ⟨a17911, trivial⟩

theorem a17913 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0447.g17913 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17914 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0447.g17914 ⟨trivial, trivial, a17913, trivial⟩

theorem a17915 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0447.g17915 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17916 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0447.g17916 ⟨a17915, trivial⟩

theorem a17917 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0447.g17917 ⟨trivial, a17916, trivial, a17914, trivial⟩

theorem a17918 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0447.g17918 ⟨a17917, a17912, a17909, a17905, trivial⟩

theorem a17919 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17919 ⟨a17918, a17897, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
