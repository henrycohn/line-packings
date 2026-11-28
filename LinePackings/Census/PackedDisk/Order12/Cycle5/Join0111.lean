module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0444
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0445
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0446
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0447
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0110

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a17760 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0444.g17760 ⟨trivial, trivial, trivial, a17759, trivial⟩

theorem a17761 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17761 ⟨trivial, a17760, trivial⟩

theorem a17762 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 767 Block0444.g17762 ⟨trivial, a17761, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17763 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0444.g17763 ⟨a17762, a17758, trivial, trivial, trivial, a17754, trivial⟩

theorem a17764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0444.g17764 ⟨a17763, a17753, trivial, trivial⟩

theorem a17765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0444.g17765 ⟨trivial, trivial, trivial, trivial⟩

theorem a17766 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0444.g17766 ⟨trivial, trivial, trivial, trivial⟩

theorem a17767 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0444.g17767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0444.g17768 ⟨a17767, trivial, a17766, trivial⟩

theorem a17769 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17769 ⟨trivial, a17768, trivial⟩

theorem a17770 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0444.g17770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17771 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0444.g17771 ⟨a17770, a17769, trivial, trivial⟩

theorem a17772 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17772 ⟨trivial, a17771, trivial⟩

theorem a17773 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17773 ⟨trivial, a17772, trivial⟩

theorem a17774 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0444.g17774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17775 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0444.g17775 ⟨trivial, trivial, a17774, trivial⟩

theorem a17776 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17776 ⟨trivial, a17775, trivial⟩

theorem a17777 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0444.g17777 ⟨trivial, a17776, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17778 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0444.g17778 ⟨a17777, a17773, trivial, trivial, a17765, trivial⟩

theorem a17779 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0444.g17779 ⟨a17778, trivial, trivial⟩

theorem a17780 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17780 ⟨trivial, a17779, trivial⟩

theorem a17781 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0444.g17781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17782 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0444.g17782 ⟨a17781, trivial, trivial⟩

theorem a17783 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0444.g17783 ⟨trivial, trivial, a17782, trivial⟩

theorem a17784 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17784 ⟨trivial, a17783, trivial⟩

theorem a17785 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0444.g17785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17786 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0444.g17786 ⟨a17785, a17784, trivial, trivial, trivial⟩

theorem a17787 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0444.g17787 ⟨trivial, trivial, trivial, trivial⟩

theorem a17788 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17788 ⟨trivial, a17787, trivial⟩

theorem a17789 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0444.g17789 ⟨trivial, a17788, trivial, trivial⟩

theorem a17790 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0444.g17790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17791 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0444.g17791 ⟨a17790, trivial, trivial⟩

theorem a17792 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17792 ⟨trivial, a17791, trivial⟩

theorem a17793 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17793 ⟨trivial, a17792, trivial⟩

theorem a17794 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0444.g17794 ⟨trivial, trivial, trivial, trivial⟩

theorem a17795 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0444.g17795 ⟨trivial, trivial, a17794, trivial⟩

theorem a17796 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17796 ⟨trivial, a17795, trivial⟩

theorem a17797 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0444.g17797 ⟨trivial, a17796, trivial, trivial, trivial, trivial, trivial⟩

theorem a17798 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0444.g17798 ⟨a17797, a17793, trivial, trivial⟩

theorem a17799 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0444.g17799 ⟨trivial, a17798, trivial⟩

theorem a17800 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0445.g17800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17801 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17801 ⟨trivial, a17800, trivial⟩

theorem a17802 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0445.g17802 ⟨trivial, a17801, trivial, trivial, trivial⟩

theorem a17803 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0445.g17803 ⟨a17802, trivial⟩

theorem a17804 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0445.g17804 ⟨trivial, a17803, trivial, trivial⟩

theorem a17805 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0445.g17805 ⟨trivial, trivial, a17804, trivial⟩

theorem a17806 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0445.g17806 ⟨trivial, trivial, trivial, trivial⟩

theorem a17807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0445.g17807 ⟨trivial, trivial, a17806, trivial⟩

theorem a17808 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17808 ⟨trivial, a17807, trivial⟩

theorem a17809 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0445.g17809 ⟨trivial, a17808, trivial, trivial, trivial⟩

theorem a17810 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17810 ⟨trivial, a17809, trivial⟩

theorem a17811 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 367 Block0445.g17811 ⟨trivial, a17810, trivial, trivial, a17805, trivial, trivial, trivial, trivial, trivial⟩

theorem a17812 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0445.g17812 ⟨a17811, a17799, trivial, a17789, trivial, trivial, trivial, a17786, trivial⟩

theorem a17813 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0445.g17813 ⟨a17812, a17780, trivial, trivial, a17764, trivial⟩

theorem a17814 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0445.g17814 ⟨a17813, a17745, trivial⟩

theorem a17815 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0445.g17815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17816 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0445.g17816 ⟨a17815, trivial, trivial⟩

theorem a17817 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17817 ⟨trivial, a17816, trivial⟩

theorem a17818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17818 ⟨trivial, a17817, trivial⟩

theorem a17819 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0445.g17819 ⟨trivial, trivial, trivial⟩

theorem a17820 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0445.g17820 ⟨trivial, trivial, trivial, trivial⟩

theorem a17821 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17821 ⟨trivial, a17820, trivial⟩

theorem a17822 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17822 ⟨trivial, a17821, trivial⟩

theorem a17823 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0445.g17823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17824 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 63 Block0445.g17824 ⟨a17823, a17822, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17825 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0445.g17825 ⟨a17824, a17819, trivial, trivial, a17818, trivial⟩

theorem a17826 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0445.g17826 ⟨a17825, trivial, trivial⟩

theorem a17827 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0445.g17827 ⟨trivial, trivial, trivial⟩

theorem a17828 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17828 ⟨trivial, a17827, trivial⟩

theorem a17829 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0445.g17829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0445.g17830 ⟨a17829, a17828, trivial, trivial⟩

theorem a17831 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0445.g17831 ⟨trivial, trivial, trivial⟩

theorem a17832 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17832 ⟨trivial, a17831, trivial⟩

theorem a17833 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0445.g17833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17834 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0445.g17834 ⟨a17833, a17832, trivial, trivial, a17830, trivial⟩

theorem a17835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0445.g17835 ⟨a17834, a17826, trivial⟩

theorem a17836 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0445.g17836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17837 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0445.g17837 ⟨a17836, trivial, trivial⟩

theorem a17838 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0445.g17838 ⟨trivial, a17837, trivial⟩

theorem a17839 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0445.g17839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0446.g17840 ⟨a17839, a17838, trivial⟩

theorem a17841 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0446.g17841 ⟨trivial, trivial, trivial, trivial⟩

theorem a17842 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17842 ⟨trivial, a17841, trivial⟩

theorem a17843 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0446.g17843 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17844 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0446.g17844 ⟨a17843, a17842, trivial⟩

theorem a17845 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17845 ⟨trivial, a17844, trivial⟩

theorem a17846 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0446.g17846 ⟨trivial, trivial, trivial, trivial⟩

theorem a17847 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0446.g17847 ⟨trivial, trivial, a17846, trivial⟩

theorem a17848 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17848 ⟨trivial, a17847, trivial⟩

theorem a17849 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0446.g17849 ⟨trivial, a17848, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17850 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0446.g17850 ⟨a17849, a17845, trivial, trivial, trivial, a17840, trivial⟩

theorem a17851 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0446.g17851 ⟨a17850, trivial, trivial⟩

theorem a17852 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0446.g17852 ⟨trivial, trivial, trivial⟩

theorem a17853 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17853 ⟨trivial, a17852, trivial⟩

theorem a17854 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17854 ⟨trivial, a17853, trivial⟩

theorem a17855 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0446.g17855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0446.g17856 ⟨a17855, a17854, trivial, trivial⟩

theorem a17857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0446.g17857 ⟨trivial, trivial, trivial⟩

theorem a17858 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17858 ⟨trivial, a17857, trivial⟩

theorem a17859 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0446.g17859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17860 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0446.g17860 ⟨a17859, a17858, trivial, trivial⟩

theorem a17861 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17861 ⟨trivial, a17860, trivial⟩

theorem a17862 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0446.g17862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17863 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0446.g17863 ⟨a17862, a17861, trivial, trivial, a17856, trivial⟩

theorem a17864 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0446.g17864 ⟨a17863, a17851, trivial⟩

theorem a17865 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17865 ⟨trivial, a17864, trivial⟩

theorem a17866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0446.g17866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17867 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0446.g17867 ⟨a17866, trivial, trivial⟩

theorem a17868 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0446.g17868 ⟨trivial, trivial, a17867, trivial⟩

theorem a17869 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0446.g17869 ⟨trivial, trivial, trivial⟩

theorem a17870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0446.g17870 ⟨trivial, trivial, trivial, trivial⟩

theorem a17871 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17871 ⟨trivial, a17870, trivial⟩

theorem a17872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0446.g17872 ⟨trivial, trivial, trivial, trivial⟩

theorem a17873 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0446.g17873 ⟨trivial, trivial, trivial, trivial, a17872, trivial⟩

theorem a17874 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0446.g17874 ⟨a17873, a17871, trivial⟩

theorem a17875 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17875 ⟨trivial, a17874, trivial⟩

theorem a17876 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0446.g17876 ⟨trivial, trivial, trivial, trivial⟩

theorem a17877 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0446.g17877 ⟨trivial, a17876, trivial⟩

theorem a17878 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0446.g17878 ⟨trivial, a17877, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17879 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0446.g17879 ⟨a17878, a17875, trivial, trivial⟩

theorem a17880 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0447.g17880 ⟨trivial, trivial, trivial⟩

theorem a17881 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17881 ⟨trivial, a17880, trivial⟩

theorem a17882 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17882 ⟨trivial, a17881, trivial⟩

theorem a17883 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0447.g17883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17884 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0447.g17884 ⟨a17883, a17882, trivial, trivial⟩

theorem a17885 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17885 ⟨trivial, a17884, trivial⟩

theorem a17886 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0447.g17886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17887 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0447.g17887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17888 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17888 ⟨trivial, a17887, trivial⟩

theorem a17889 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0447.g17889 ⟨trivial, a17888, trivial, trivial, trivial, a17886, trivial⟩

theorem a17890 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0447.g17890 ⟨a17889, a17885, a17879, trivial⟩

theorem a17891 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17891 ⟨trivial, a17890, trivial⟩

theorem a17892 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0447.g17892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17893 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0447.g17893 ⟨trivial, trivial, trivial⟩

theorem a17894 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17894 ⟨trivial, a17893, trivial⟩

theorem a17895 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0447.g17895 ⟨trivial, a17894, trivial, trivial, trivial⟩

theorem a17896 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0447.g17896 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17897 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17897 ⟨trivial, a17896, trivial⟩

theorem a17898 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0447.g17898 ⟨trivial, a17897, trivial, a17895, trivial⟩

theorem a17899 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17899 ⟨trivial, a17898, trivial⟩

theorem a17900 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0447.g17900 ⟨trivial, a17899, trivial, trivial, trivial, trivial, a17892, trivial⟩

theorem a17901 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0447.g17901 ⟨a17900, a17891, trivial, a17869, trivial, trivial, a17868, trivial⟩

theorem a17902 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0447.g17902 ⟨a17901, a17865, trivial, trivial, a17835, trivial⟩

theorem a17903 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0447.g17903 ⟨a17902, trivial, trivial⟩

theorem a17904 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0447.g17904 ⟨trivial, trivial, trivial⟩

theorem a17905 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0447.g17905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17906 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0447.g17906 ⟨a17905, trivial, trivial, trivial, a17904, trivial⟩

theorem a17907 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0447.g17907 ⟨a17906, trivial, trivial⟩

theorem a17908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0447.g17908 ⟨trivial, trivial, trivial⟩

theorem a17909 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17909 ⟨trivial, a17908, trivial⟩

theorem a17910 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0447.g17910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0447.g17911 ⟨a17910, a17909, trivial, trivial⟩

theorem a17912 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0447.g17912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17913 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0447.g17913 ⟨a17912, trivial, trivial, trivial, a17911, trivial⟩

theorem a17914 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0447.g17914 ⟨a17913, a17907, trivial⟩

theorem a17915 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0447.g17915 ⟨trivial, a17914, trivial⟩

theorem a17916 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0447.g17916 ⟨trivial, trivial, trivial, trivial⟩

theorem a17917 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0447.g17917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17918 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0447.g17918 ⟨a17917, trivial, trivial⟩

theorem a17919 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0447.g17919 ⟨trivial, trivial, a17918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
