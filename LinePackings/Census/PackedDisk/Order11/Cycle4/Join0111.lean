module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0444
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0445
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0446
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0447
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0110

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a17760 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block0444.g17760 ⟨a17759, a17758, trivial, a17755, a17754, trivial, trivial, a17753, trivial⟩

theorem a17761 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 1 Block0444.g17761 ⟨a17760, a17750, a17741, a17736, trivial, trivial⟩

theorem a17762 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0444.g17762 ⟨a17761, a17733, trivial⟩

theorem a17763 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0444.g17763 ⟨trivial, trivial, trivial⟩

theorem a17764 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0444.g17764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17765 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0444.g17765 ⟨a17764, a17763, trivial⟩

theorem a17766 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0444.g17766 ⟨trivial, trivial, trivial, trivial⟩

theorem a17767 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0444.g17767 ⟨trivial, trivial, a17766, trivial⟩

theorem a17768 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17768 ⟨trivial, a17767, trivial⟩

theorem a17769 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0444.g17769 ⟨trivial, a17768, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17770 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0444.g17770 ⟨a17769, a17765, trivial⟩

theorem a17771 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0444.g17771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17772 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0444.g17772 ⟨trivial, trivial, trivial, a17771, trivial⟩

theorem a17773 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0444.g17773 ⟨trivial, trivial, trivial, trivial⟩

theorem a17774 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0444.g17774 ⟨trivial, trivial, trivial, trivial⟩

theorem a17775 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17775 ⟨trivial, a17774, trivial⟩

theorem a17776 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0444.g17776 ⟨trivial, a17775, trivial, a17773, trivial⟩

theorem a17777 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0444.g17777 ⟨trivial, trivial, trivial⟩

theorem a17778 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0444.g17778 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17779 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0444.g17779 ⟨a17778, a17777, trivial⟩

theorem a17780 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0444.g17780 ⟨trivial, trivial, trivial, trivial⟩

theorem a17781 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17781 ⟨trivial, a17780, trivial⟩

theorem a17782 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17782 ⟨trivial, a17781, trivial⟩

theorem a17783 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0444.g17783 ⟨trivial, trivial, trivial, trivial⟩

theorem a17784 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17784 ⟨trivial, a17783, trivial⟩

theorem a17785 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0444.g17785 ⟨trivial, a17784, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17786 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0444.g17786 ⟨a17785, a17782, a17779, trivial⟩

theorem a17787 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17787 ⟨trivial, a17786, trivial⟩

theorem a17788 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0444.g17788 ⟨trivial, trivial, trivial⟩

theorem a17789 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17789 ⟨trivial, a17788, trivial⟩

theorem a17790 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0444.g17790 ⟨trivial, a17789, trivial, trivial⟩

theorem a17791 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0444.g17791 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17792 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0444.g17792 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17793 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0444.g17793 ⟨trivial, trivial, trivial, trivial⟩

theorem a17794 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17794 ⟨trivial, a17793, trivial⟩

theorem a17795 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17795 ⟨trivial, a17794, trivial⟩

theorem a17796 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0444.g17796 ⟨trivial, a17795, trivial, trivial, trivial⟩

theorem a17797 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0444.g17797 ⟨trivial, a17796, trivial⟩

theorem a17798 : GoodAt (mkPar 11 4) tab11 [8, 5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0444.g17798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17799 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block0444.g17799 ⟨a17798, a17797, trivial, a17792, a17791, trivial, trivial, trivial, a17790, trivial⟩

theorem a17800 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0445.g17800 ⟨a17799, a17787, a17776, a17772, trivial, a17770, trivial⟩

theorem a17801 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0445.g17801 ⟨a17800, a17762, trivial⟩

theorem a17802 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0445.g17802 ⟨trivial, trivial, trivial⟩

theorem a17803 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0445.g17803 ⟨trivial, trivial, a17802, trivial⟩

theorem a17804 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0445.g17804 ⟨trivial, trivial, trivial⟩

theorem a17805 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17805 ⟨trivial, a17804, trivial⟩

theorem a17806 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0445.g17806 ⟨trivial, a17805, a17803, trivial⟩

theorem a17807 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0445.g17807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17808 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0445.g17808 ⟨a17807, trivial, trivial, trivial⟩

theorem a17809 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0445.g17809 ⟨a17808, trivial, trivial⟩

theorem a17810 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0445.g17810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17811 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0445.g17811 ⟨a17810, trivial, trivial⟩

theorem a17812 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17812 ⟨trivial, a17811, trivial⟩

theorem a17813 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0445.g17813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17814 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0445.g17814 ⟨a17813, a17812, a17809, trivial⟩

theorem a17815 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17815 ⟨trivial, trivial, trivial, trivial⟩

theorem a17816 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17816 ⟨trivial, a17815, trivial⟩

theorem a17817 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0445.g17817 ⟨a17816, trivial⟩

theorem a17818 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17818 ⟨trivial, trivial, trivial, trivial⟩

theorem a17819 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17819 ⟨trivial, trivial, trivial, trivial⟩

theorem a17820 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17820 ⟨trivial, a17819, trivial⟩

theorem a17821 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0445.g17821 ⟨trivial, a17820, a17818, trivial⟩

theorem a17822 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0445.g17822 ⟨a17821, a17817, a17814, trivial⟩

theorem a17823 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17823 ⟨trivial, trivial, trivial, trivial⟩

theorem a17824 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17824 ⟨trivial, a17823, trivial⟩

theorem a17825 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0445.g17825 ⟨trivial, a17824, trivial, trivial⟩

theorem a17826 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17826 ⟨trivial, trivial, trivial, trivial⟩

theorem a17827 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17827 ⟨trivial, a17826, trivial⟩

theorem a17828 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0445.g17828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17829 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17829 ⟨trivial, trivial, trivial, trivial⟩

theorem a17830 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17830 ⟨trivial, a17829, trivial⟩

theorem a17831 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 42 Block0445.g17831 ⟨trivial, a17830, trivial, a17828, trivial, a17827, trivial⟩

theorem a17832 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0445.g17832 ⟨a17831, a17825, trivial, trivial⟩

theorem a17833 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0445.g17833 ⟨a17832, trivial⟩

theorem a17834 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17834 ⟨trivial, trivial, trivial, trivial⟩

theorem a17835 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0445.g17835 ⟨trivial, trivial, a17834, trivial⟩

theorem a17836 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17836 ⟨trivial, trivial, trivial, trivial⟩

theorem a17837 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0445.g17837 ⟨trivial, a17836, trivial⟩

theorem a17838 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block0445.g17838 ⟨trivial, a17837, a17835, trivial, trivial⟩

theorem a17839 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0445.g17839 ⟨trivial, trivial, trivial, trivial⟩

theorem a17840 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0446.g17840 ⟨trivial, trivial, trivial, trivial⟩

theorem a17841 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0446.g17841 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17842 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0446.g17842 ⟨a17841, a17840, trivial⟩

theorem a17843 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0446.g17843 ⟨trivial, trivial, trivial, trivial⟩

theorem a17844 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17844 ⟨trivial, a17843, trivial⟩

theorem a17845 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0446.g17845 ⟨trivial, a17844, trivial, trivial, trivial, trivial, trivial⟩

theorem a17846 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0446.g17846 ⟨a17845, a17842, trivial⟩

theorem a17847 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17847 ⟨trivial, a17846, trivial⟩

theorem a17848 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0446.g17848 ⟨trivial, trivial, trivial, trivial⟩

theorem a17849 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0446.g17849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17850 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0446.g17850 ⟨trivial, trivial, trivial⟩

theorem a17851 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17851 ⟨trivial, a17850, trivial⟩

theorem a17852 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0446.g17852 ⟨trivial, a17851, trivial, trivial⟩

theorem a17853 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17853 ⟨trivial, a17852, trivial⟩

theorem a17854 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0446.g17854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17855 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0446.g17855 ⟨a17854, a17853, trivial, a17849, trivial, trivial, a17848, trivial⟩

theorem a17856 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 1 Block0446.g17856 ⟨a17855, a17847, a17839, a17838, trivial, trivial⟩

theorem a17857 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0446.g17857 ⟨a17856, a17833, trivial⟩

theorem a17858 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0446.g17858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17859 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0446.g17859 ⟨a17858, trivial, trivial, trivial⟩

theorem a17860 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0446.g17860 ⟨a17859, trivial⟩

theorem a17861 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0446.g17861 ⟨trivial, trivial, trivial, trivial⟩

theorem a17862 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17862 ⟨trivial, a17861, trivial⟩

theorem a17863 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17863 ⟨trivial, a17862, trivial⟩

theorem a17864 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0446.g17864 ⟨trivial, trivial, trivial⟩

theorem a17865 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0446.g17865 ⟨trivial, a17864, a17863, trivial⟩

theorem a17866 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0446.g17866 ⟨trivial, trivial, trivial, trivial⟩

theorem a17867 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17867 ⟨trivial, a17866, trivial⟩

theorem a17868 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0446.g17868 ⟨trivial, a17867, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17869 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0446.g17869 ⟨a17868, a17865, trivial, trivial, trivial⟩

theorem a17870 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0446.g17870 ⟨a17869, a17860, trivial⟩

theorem a17871 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0446.g17871 ⟨trivial, trivial, trivial⟩

theorem a17872 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0446.g17872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17873 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0446.g17873 ⟨a17872, a17871, trivial⟩

theorem a17874 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0446.g17874 ⟨trivial, trivial, trivial, trivial⟩

theorem a17875 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17875 ⟨trivial, a17874, trivial⟩

theorem a17876 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0446.g17876 ⟨trivial, a17875, trivial⟩

theorem a17877 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0446.g17877 ⟨trivial, trivial, trivial⟩

theorem a17878 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0446.g17878 ⟨trivial, a17877, a17876, trivial⟩

theorem a17879 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0446.g17879 ⟨trivial, trivial, trivial⟩

theorem a17880 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17880 ⟨trivial, a17879, trivial⟩

theorem a17881 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17881 ⟨trivial, a17880, trivial⟩

theorem a17882 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0447.g17882 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17883 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0447.g17883 ⟨a17882, trivial, trivial⟩

theorem a17884 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0447.g17884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17885 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17885 ⟨a17884, a17883, trivial⟩

theorem a17886 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17886 ⟨trivial, a17885, trivial⟩

theorem a17887 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17887 ⟨trivial, trivial, trivial, trivial⟩

theorem a17888 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17888 ⟨trivial, trivial, trivial, trivial⟩

theorem a17889 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17889 ⟨trivial, trivial, trivial, trivial⟩

theorem a17890 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17890 ⟨trivial, a17889, trivial⟩

theorem a17891 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 174 Block0447.g17891 ⟨trivial, a17890, trivial, a17888, trivial, trivial, trivial, a17887, trivial⟩

theorem a17892 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0447.g17892 ⟨a17891, a17886, a17881, a17878, trivial, a17873, trivial⟩

theorem a17893 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17893 ⟨a17892, a17870, trivial⟩

theorem a17894 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0447.g17894 ⟨trivial, trivial, trivial⟩

theorem a17895 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17895 ⟨trivial, a17894, trivial⟩

theorem a17896 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17896 ⟨a17895, a17893, trivial⟩

theorem a17897 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0447.g17897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17898 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0447.g17898 ⟨a17897, trivial, trivial⟩

theorem a17899 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17899 ⟨trivial, trivial, trivial, trivial⟩

theorem a17900 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17900 ⟨trivial, a17899, trivial⟩

theorem a17901 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0447.g17901 ⟨trivial, a17900, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17902 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17902 ⟨a17901, a17898, trivial⟩

theorem a17903 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17903 ⟨trivial, trivial, trivial, trivial⟩

theorem a17904 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17904 ⟨trivial, trivial, trivial, trivial⟩

theorem a17905 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0447.g17905 ⟨trivial, trivial, a17904, trivial⟩

theorem a17906 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0447.g17906 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17907 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0447.g17907 ⟨a17906, trivial, trivial⟩

theorem a17908 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0447.g17908 ⟨trivial, trivial, trivial⟩

theorem a17909 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0447.g17909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17910 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0447.g17910 ⟨a17909, a17908, trivial⟩

theorem a17911 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17911 ⟨trivial, a17910, trivial⟩

theorem a17912 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17912 ⟨trivial, trivial, trivial, trivial⟩

theorem a17913 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17913 ⟨trivial, a17912, trivial⟩

theorem a17914 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0447.g17914 ⟨trivial, a17913, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17915 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0447.g17915 ⟨a17914, a17911, a17907, trivial⟩

theorem a17916 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0447.g17916 ⟨trivial, a17915, trivial⟩

theorem a17917 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0447.g17917 ⟨trivial, trivial, trivial, trivial⟩

theorem a17918 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0447.g17918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17919 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 4, 3, 0, 5, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0447.g17919 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
