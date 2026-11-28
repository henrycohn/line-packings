module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2444
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2445
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2446
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2447
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0600
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0601
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0606
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0608
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0610

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a97760 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2444.g97760 ⟨a97759, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97761 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2444.g97761 ⟨a97760, trivial, trivial⟩

theorem a97762 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97762 ⟨trivial, a97761, trivial⟩

theorem a97763 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2444.g97763 ⟨trivial, trivial, trivial, trivial⟩

theorem a97764 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97764 ⟨trivial, a97763, trivial⟩

theorem a97765 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2444.g97765 ⟨trivial, a97764, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97766 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2444.g97766 ⟨a97765, a97762, a97758, a97757, trivial⟩

theorem a97767 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2444.g97767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2444.g97768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97769 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2444.g97769 ⟨a97768, trivial, trivial⟩

theorem a97770 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2444.g97770 ⟨trivial, trivial, a97769, trivial⟩

theorem a97771 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2444.g97771 ⟨trivial, trivial, a97770, trivial⟩

theorem a97772 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2444.g97772 ⟨trivial, trivial, trivial, trivial⟩

theorem a97773 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97773 ⟨trivial, a97772, trivial⟩

theorem a97774 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2444.g97774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97775 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2444.g97775 ⟨trivial, trivial, trivial⟩

theorem a97776 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97776 ⟨trivial, a97775, trivial⟩

theorem a97777 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2444.g97777 ⟨trivial, a97776, trivial, trivial⟩

theorem a97778 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2444.g97778 ⟨trivial, trivial, trivial, trivial⟩

theorem a97779 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97779 ⟨trivial, a97778, trivial⟩

theorem a97780 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97780 ⟨trivial, a97779, trivial⟩

theorem a97781 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2444.g97781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2444.g97782 ⟨a97781, a97780, a97777, a97774, trivial, trivial, a97773, trivial⟩

theorem a97783 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2444.g97783 ⟨a97782, trivial, trivial⟩

theorem a97784 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2444.g97784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97785 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2444.g97785 ⟨a97784, trivial, trivial⟩

theorem a97786 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2444.g97786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97787 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2444.g97787 ⟨a97786, trivial, trivial⟩

theorem a97788 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97788 ⟨trivial, a97787, trivial⟩

theorem a97789 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2444.g97789 ⟨trivial, a97788, a97785, trivial⟩

theorem a97790 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2444.g97790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97791 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2444.g97791 ⟨a97790, trivial, trivial⟩

theorem a97792 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97792 ⟨trivial, a97791, trivial⟩

theorem a97793 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2444.g97793 ⟨trivial, trivial, trivial⟩

theorem a97794 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2444.g97794 ⟨trivial, a97793, trivial, trivial⟩

theorem a97795 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2444.g97795 ⟨trivial, trivial, trivial, trivial⟩

theorem a97796 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2444.g97796 ⟨trivial, trivial, a97795, trivial, trivial, trivial, a97794, trivial⟩

theorem a97797 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2444.g97797 ⟨a97796, a97792, a97789, a97783, trivial⟩

theorem a97798 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2444.g97798 ⟨trivial, a97797, trivial⟩

theorem a97799 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2444.g97799 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97800 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2445.g97800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97801 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2445.g97801 ⟨trivial, trivial, a97800, trivial⟩

theorem a97802 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2445.g97802 ⟨trivial, trivial, trivial, trivial⟩

theorem a97803 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97803 ⟨trivial, a97802, trivial⟩

theorem a97804 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97804 ⟨trivial, a97803, trivial⟩

theorem a97805 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2445.g97805 ⟨trivial, a97804, trivial, trivial⟩

theorem a97806 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2445.g97806 ⟨trivial, trivial, trivial, trivial⟩

theorem a97807 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97807 ⟨trivial, a97806, trivial⟩

theorem a97808 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2445.g97808 ⟨trivial, a97807, trivial, trivial, a97805, trivial⟩

theorem a97809 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97809 ⟨trivial, a97808, trivial⟩

theorem a97810 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2445.g97810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97811 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2445.g97811 ⟨a97810, a97809, a97801, trivial, trivial, trivial, trivial, a97799, trivial⟩

theorem a97812 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2445.g97812 ⟨a97811, a97798, a97771, a97767, a97766, trivial⟩

theorem a97813 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2445.g97813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97814 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97814 ⟨trivial, a97813, trivial⟩

theorem a97815 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2445.g97815 ⟨a97814, a97812, trivial⟩

theorem a97816 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2445.g97816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97817 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97817 ⟨trivial, a97816, trivial⟩

theorem a97818 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2445.g97818 ⟨trivial, a97817, trivial, trivial, trivial, trivial, trivial⟩

theorem a97819 : GoodAt (mkPar 12 5) tab12 [4, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2445.g97819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97820 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2445.g97820 ⟨trivial, trivial, trivial, trivial⟩

theorem a97821 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2445.g97821 ⟨trivial, trivial, a97820, trivial, trivial⟩

theorem a97822 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2445.g97822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97823 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97823 ⟨trivial, a97822, trivial⟩

theorem a97824 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2445.g97824 ⟨trivial, a97823, trivial, trivial, trivial, trivial⟩

theorem a97825 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2445.g97825 ⟨trivial, trivial, a97824, trivial⟩

theorem a97826 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2445.g97826 ⟨trivial, trivial, trivial, trivial⟩

theorem a97827 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2445.g97827 ⟨trivial, a97826, trivial, trivial⟩

theorem a97828 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97828 ⟨trivial, a97827, trivial⟩

theorem a97829 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2445.g97829 ⟨trivial, a97828, trivial, trivial, trivial, trivial⟩

theorem a97830 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2445.g97830 ⟨trivial, trivial, trivial⟩

theorem a97831 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2445.g97831 ⟨trivial, a97830, trivial, trivial⟩

theorem a97832 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2445.g97832 ⟨trivial, a97831, trivial, trivial⟩

theorem a97833 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2445.g97833 ⟨trivial, trivial, trivial, trivial⟩

theorem a97834 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2445.g97834 ⟨trivial, trivial, trivial, trivial⟩

theorem a97835 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97835 ⟨trivial, a97834, trivial⟩

theorem a97836 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block2445.g97836 ⟨trivial, a97835, a97833, trivial, a97832, trivial⟩

theorem a97837 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2445.g97837 ⟨trivial, a97836, trivial⟩

theorem a97838 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2445.g97838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97839 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2445.g97839 ⟨a97838, a97837, trivial, trivial, trivial, a97829, trivial⟩

theorem a97840 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97840 ⟨trivial, a97839, trivial⟩

theorem a97841 : GoodAt (mkPar 12 5) tab12 [6, 9, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2446.g97841 ⟨trivial, trivial, trivial, trivial⟩

theorem a97842 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2446.g97842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97843 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2446.g97843 ⟨a97842, trivial⟩

theorem a97844 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 191 Block2446.g97844 ⟨a97843, trivial, a97841, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97845 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 46 Block2446.g97845 ⟨a97844, a97840, a97825, a97821, trivial, a97819, trivial, trivial, trivial, a97818, trivial⟩

theorem a97846 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2446.g97846 ⟨a97845, a97815, a97753, a97740, trivial, trivial, trivial, trivial, a97734, trivial⟩

theorem a97847 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2446.g97847 ⟨a97846, a97693, a97368, a97331, trivial, trivial, a97316, trivial⟩

theorem a97848 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2446.g97848 ⟨a97847, a97075, a96206, a96148, trivial⟩

theorem a97849 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2446.g97849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97850 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97850 ⟨trivial, a97849, trivial⟩

theorem a97851 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2446.g97851 ⟨a97850, trivial⟩

theorem a97852 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2446.g97852 ⟨trivial, a97851, trivial, trivial, trivial⟩

theorem a97853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2446.g97853 ⟨a97852, trivial, trivial⟩

theorem a97854 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2446.g97854 ⟨a97853, trivial⟩

theorem a97855 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2446.g97855 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97856 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2446.g97856 ⟨a97855, trivial, trivial, trivial⟩

theorem a97857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2446.g97857 ⟨a97856, a97854, trivial⟩

theorem a97858 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2446.g97858 ⟨trivial, trivial, trivial⟩

theorem a97859 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2446.g97859 ⟨a97858, trivial⟩

theorem a97860 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97860 ⟨trivial, a97859, trivial⟩

theorem a97861 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2446.g97861 ⟨trivial, a97860, trivial, trivial⟩

theorem a97862 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2446.g97862 ⟨a97861, trivial, trivial⟩

theorem a97863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2446.g97863 ⟨trivial, trivial, trivial, trivial⟩

theorem a97864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2446.g97864 ⟨a97863, a97862, trivial⟩

theorem a97865 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2446.g97865 ⟨trivial, trivial, trivial, trivial⟩

theorem a97866 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97866 ⟨trivial, a97865, trivial⟩

theorem a97867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2446.g97867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97868 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97868 ⟨trivial, a97867, trivial⟩

theorem a97869 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97869 ⟨trivial, a97868, trivial⟩

theorem a97870 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97870 ⟨trivial, a97869, trivial⟩

theorem a97871 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2446.g97871 ⟨trivial, trivial, trivial, trivial⟩

theorem a97872 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97872 ⟨trivial, a97871, trivial⟩

theorem a97873 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2446.g97873 ⟨trivial, a97872, trivial⟩

theorem a97874 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2446.g97874 ⟨trivial, trivial, a97873, trivial, trivial, trivial, trivial, trivial⟩

theorem a97875 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2446.g97875 ⟨a97874, a97870, trivial, trivial, a97866, trivial⟩

theorem a97876 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2446.g97876 ⟨a97875, a97864, trivial⟩

theorem a97877 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2446.g97877 ⟨trivial, trivial, trivial, trivial⟩

theorem a97878 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2446.g97878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97879 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2446.g97879 ⟨a97878, trivial, trivial, trivial, a97877, trivial⟩

theorem a97880 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2447.g97880 ⟨a97879, a97876, trivial⟩

theorem a97881 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97881 ⟨trivial, a97880, trivial⟩

theorem a97882 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2447.g97882 ⟨trivial, trivial, trivial⟩

theorem a97883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97883 ⟨trivial, a97882, trivial⟩

theorem a97884 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2447.g97884 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97885 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2447.g97885 ⟨a97884, a97883, trivial⟩

theorem a97886 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97886 ⟨trivial, a97885, trivial⟩

theorem a97887 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2447.g97887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97888 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2447.g97888 ⟨a97887, trivial, trivial⟩

theorem a97889 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2447.g97889 ⟨trivial, trivial, trivial⟩

theorem a97890 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97890 ⟨trivial, a97889, trivial⟩

theorem a97891 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2447.g97891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97892 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2447.g97892 ⟨a97891, a97890, a97888, trivial⟩

theorem a97893 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97893 ⟨trivial, a97892, trivial⟩

theorem a97894 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2447.g97894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97895 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97895 ⟨trivial, a97894, trivial⟩

theorem a97896 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2447.g97896 ⟨trivial, a97895, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97897 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2447.g97897 ⟨a97896, a97893, trivial, trivial, trivial, a97886, trivial⟩

theorem a97898 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2447.g97898 ⟨a97897, a97881, a97857, trivial⟩

theorem a97899 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2447.g97899 ⟨trivial, trivial, trivial⟩

theorem a97900 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2447.g97900 ⟨trivial, trivial, a97899, trivial⟩

theorem a97901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2447.g97901 ⟨trivial, trivial, trivial⟩

theorem a97902 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2447.g97902 ⟨a97901, trivial⟩

theorem a97903 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2447.g97903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97904 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2447.g97904 ⟨a97903, trivial, trivial⟩

theorem a97905 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97905 ⟨trivial, a97904, trivial⟩

theorem a97906 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2447.g97906 ⟨trivial, a97905, trivial, trivial⟩

theorem a97907 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2447.g97907 ⟨trivial, trivial, trivial, trivial⟩

theorem a97908 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2447.g97908 ⟨a97907, trivial⟩

theorem a97909 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2447.g97909 ⟨trivial, a97908, trivial, trivial⟩

theorem a97910 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2447.g97910 ⟨trivial, trivial, a97909, trivial, trivial, trivial, trivial⟩

theorem a97911 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2447.g97911 ⟨a97910, a97906, trivial, trivial⟩

theorem a97912 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2447.g97912 ⟨a97911, a97902, trivial⟩

theorem a97913 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2447.g97913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97914 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2447.g97914 ⟨a97913, trivial, trivial, trivial, trivial, trivial⟩

theorem a97915 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2447.g97915 ⟨a97914, a97912, trivial⟩

theorem a97916 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2447.g97916 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97917 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2447.g97917 ⟨a97916, trivial, trivial⟩

theorem a97918 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97918 ⟨trivial, a97917, trivial⟩

theorem a97919 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2447.g97919 ⟨trivial, a97918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
