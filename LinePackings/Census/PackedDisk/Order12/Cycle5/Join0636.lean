module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2544
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2545
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2546
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2547
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0635

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a101760 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2544.g101760 ⟨a101759, trivial, trivial⟩

theorem a101761 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2544.g101761 ⟨trivial, trivial, trivial, trivial⟩

theorem a101762 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2544.g101762 ⟨trivial, trivial, trivial, trivial⟩

theorem a101763 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2544.g101763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101764 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2544.g101764 ⟨a101763, a101762, trivial⟩

theorem a101765 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2544.g101765 ⟨trivial, trivial, trivial, trivial⟩

theorem a101766 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2544.g101766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101767 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2544.g101767 ⟨a101766, trivial, trivial, trivial, trivial, trivial, a101765, trivial⟩

theorem a101768 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2544.g101768 ⟨a101767, a101764, a101761, trivial, trivial⟩

theorem a101769 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2544.g101769 ⟨trivial, trivial, trivial, trivial⟩

theorem a101770 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2544.g101770 ⟨trivial, a101769, trivial⟩

theorem a101771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2544.g101771 ⟨trivial, a101770, trivial, trivial, trivial, trivial⟩

theorem a101772 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2544.g101772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101773 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2544.g101773 ⟨trivial, a101772, trivial⟩

theorem a101774 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2544.g101774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101775 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2544.g101775 ⟨a101774, a101773, trivial, trivial, trivial, trivial, a101771, trivial⟩

theorem a101776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2544.g101776 ⟨a101775, a101768, trivial⟩

theorem a101777 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2544.g101777 ⟨trivial, a101776, trivial⟩

theorem a101778 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2544.g101778 ⟨trivial, trivial, trivial⟩

theorem a101779 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2544.g101779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101780 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2544.g101780 ⟨a101779, a101778, trivial, trivial, trivial⟩

theorem a101781 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2544.g101781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101782 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2544.g101782 ⟨a101781, trivial, a101780, trivial⟩

theorem a101783 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2544.g101783 ⟨trivial, trivial, trivial, trivial⟩

theorem a101784 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2544.g101784 ⟨trivial, a101783, trivial⟩

theorem a101785 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2544.g101785 ⟨trivial, a101784, trivial, trivial, trivial⟩

theorem a101786 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2544.g101786 ⟨trivial, trivial, a101785, trivial⟩

theorem a101787 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2544.g101787 ⟨trivial, trivial, trivial⟩

theorem a101788 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2544.g101788 ⟨trivial, a101787, trivial⟩

theorem a101789 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2544.g101789 ⟨trivial, a101788, trivial, trivial⟩

theorem a101790 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2544.g101790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101791 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2544.g101791 ⟨trivial, a101790, trivial⟩

theorem a101792 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2544.g101792 ⟨trivial, a101791, trivial⟩

theorem a101793 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2544.g101793 ⟨trivial, a101792, trivial, a101789, trivial⟩

theorem a101794 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2544.g101794 ⟨trivial, trivial, trivial, trivial⟩

theorem a101795 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2544.g101795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101796 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2544.g101796 ⟨a101795, a101794, trivial, trivial, trivial⟩

theorem a101797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2544.g101797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101798 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2544.g101798 ⟨trivial, a101797, trivial⟩

theorem a101799 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2544.g101799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101800 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2545.g101800 ⟨a101799, a101798, a101796, trivial⟩

theorem a101801 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2545.g101801 ⟨trivial, a101800, trivial⟩

theorem a101802 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2545.g101802 ⟨trivial, trivial, trivial, trivial⟩

theorem a101803 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 7, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2545.g101803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101804 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2545.g101804 ⟨trivial, trivial, a101803, trivial⟩

theorem a101805 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2545.g101805 ⟨a101804, trivial⟩

theorem a101806 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 510 Block2545.g101806 ⟨a101805, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a101802, trivial⟩

theorem a101807 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2545.g101807 ⟨a101806, a101801, trivial, a101793, a101786, trivial, trivial, a101782, trivial⟩

theorem a101808 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2545.g101808 ⟨a101807, a101777, trivial, trivial⟩

theorem a101809 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2545.g101809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2545.g101810 ⟨a101809, trivial, trivial⟩

theorem a101811 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2545.g101811 ⟨trivial, a101810, trivial⟩

theorem a101812 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2545.g101812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101813 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2545.g101813 ⟨a101812, a101811, trivial, trivial⟩

theorem a101814 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2545.g101814 ⟨trivial, trivial, trivial⟩

theorem a101815 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2545.g101815 ⟨trivial, trivial, trivial, trivial⟩

theorem a101816 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2545.g101816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a101815, trivial⟩

theorem a101817 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2545.g101817 ⟨a101816, a101814, trivial, trivial, trivial⟩

theorem a101818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2545.g101818 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101819 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2545.g101819 ⟨trivial, trivial, trivial⟩

theorem a101820 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2545.g101820 ⟨trivial, a101819, trivial, trivial, trivial, trivial, a101818, trivial⟩

theorem a101821 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2545.g101821 ⟨a101820, a101817, trivial⟩

theorem a101822 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2545.g101822 ⟨trivial, a101821, trivial⟩

theorem a101823 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2545.g101823 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101824 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2545.g101824 ⟨trivial, trivial, a101823, trivial⟩

theorem a101825 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2545.g101825 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2545.g101826 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101827 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2545.g101827 ⟨trivial, a101826, trivial⟩

theorem a101828 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2545.g101828 ⟨trivial, a101827, a101825, trivial⟩

theorem a101829 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2545.g101829 ⟨trivial, a101828, trivial⟩

theorem a101830 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2545.g101830 ⟨trivial, a101829, trivial, trivial, trivial, trivial, a101824, trivial⟩

theorem a101831 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2545.g101831 ⟨a101830, a101822, trivial, trivial⟩

theorem a101832 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2545.g101832 ⟨trivial, a101831, trivial⟩

theorem a101833 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2545.g101833 ⟨trivial, trivial, trivial, trivial⟩

theorem a101834 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2545.g101834 ⟨a101833, a101832, a101813, trivial⟩

theorem a101835 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2545.g101835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2545.g101836 ⟨trivial, trivial, a101835, trivial⟩

theorem a101837 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2545.g101837 ⟨trivial, trivial, trivial⟩

theorem a101838 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2545.g101838 ⟨trivial, a101837, trivial, trivial⟩

theorem a101839 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2545.g101839 ⟨trivial, trivial, a101838, trivial⟩

theorem a101840 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2546.g101840 ⟨trivial, trivial, trivial⟩

theorem a101841 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101841 ⟨trivial, a101840, trivial⟩

theorem a101842 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2546.g101842 ⟨trivial, a101841, trivial, trivial⟩

theorem a101843 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2546.g101843 ⟨trivial, trivial, trivial, trivial⟩

theorem a101844 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101844 ⟨trivial, a101843, trivial⟩

theorem a101845 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2546.g101845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101846 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2546.g101846 ⟨a101845, a101844, trivial, trivial, trivial, trivial⟩

theorem a101847 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101847 ⟨trivial, a101846, trivial⟩

theorem a101848 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101848 ⟨trivial, a101847, trivial⟩

theorem a101849 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2546.g101849 ⟨trivial, trivial, trivial⟩

theorem a101850 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2546.g101850 ⟨a101849, trivial⟩

theorem a101851 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block2546.g101851 ⟨a101850, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101852 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2546.g101852 ⟨a101851, a101848, a101842, a101839, trivial, trivial, a101836, trivial⟩

theorem a101853 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2546.g101853 ⟨a101852, trivial, trivial⟩

theorem a101854 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101854 ⟨trivial, a101853, trivial⟩

theorem a101855 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2546.g101855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101856 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2546.g101856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101857 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2546.g101857 ⟨a101856, trivial, a101855, trivial⟩

theorem a101858 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101858 ⟨trivial, a101857, trivial⟩

theorem a101859 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2546.g101859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101860 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2546.g101860 ⟨a101859, a101858, trivial, trivial, trivial⟩

theorem a101861 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2546.g101861 ⟨trivial, trivial, trivial, trivial⟩

theorem a101862 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2546.g101862 ⟨trivial, trivial, a101861, trivial⟩

theorem a101863 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2546.g101863 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101864 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2546.g101864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101865 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2546.g101865 ⟨a101864, trivial, a101863, trivial⟩

theorem a101866 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101866 ⟨trivial, a101865, trivial⟩

theorem a101867 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2546.g101867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101868 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2546.g101868 ⟨a101867, a101866, trivial, trivial, trivial⟩

theorem a101869 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101869 ⟨trivial, a101868, trivial⟩

theorem a101870 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2546.g101870 ⟨trivial, a101869, trivial, trivial⟩

theorem a101871 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2546.g101871 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101872 ⟨trivial, a101871, trivial⟩

theorem a101873 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101873 ⟨trivial, a101872, trivial⟩

theorem a101874 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2546.g101874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101875 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2546.g101875 ⟨a101874, a101873, trivial, trivial⟩

theorem a101876 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2546.g101876 ⟨trivial, a101875, trivial⟩

theorem a101877 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2546.g101877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101878 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2546.g101878 ⟨a101877, a101876, a101870, a101862, trivial, trivial, trivial, a101860, trivial⟩

theorem a101879 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2546.g101879 ⟨a101878, a101854, a101834, trivial, trivial, a101808, trivial⟩

theorem a101880 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2547.g101880 ⟨a101879, a101760, trivial⟩

theorem a101881 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2547.g101881 ⟨trivial, trivial, trivial⟩

theorem a101882 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101882 ⟨trivial, a101881, trivial⟩

theorem a101883 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2547.g101883 ⟨trivial, a101882, trivial, trivial⟩

theorem a101884 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2547.g101884 ⟨trivial, a101883, trivial, trivial, trivial, trivial, trivial⟩

theorem a101885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2547.g101885 ⟨a101884, trivial, trivial⟩

theorem a101886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2547.g101886 ⟨trivial, trivial, trivial, trivial⟩

theorem a101887 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2547.g101887 ⟨trivial, trivial, trivial, trivial, trivial, a101886, trivial⟩

theorem a101888 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2547.g101888 ⟨a101887, a101885, trivial⟩

theorem a101889 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101889 ⟨trivial, a101888, trivial⟩

theorem a101890 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2547.g101890 ⟨a101889, a101880, trivial⟩

theorem a101891 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2547.g101891 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101892 ⟨trivial, a101891, trivial⟩

theorem a101893 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2547.g101893 ⟨trivial, trivial, trivial⟩

theorem a101894 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2547.g101894 ⟨trivial, a101893, trivial, trivial, trivial, trivial⟩

theorem a101895 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2547.g101895 ⟨trivial, trivial, trivial, a101894, trivial⟩

theorem a101896 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2547.g101896 ⟨trivial, trivial, trivial⟩

theorem a101897 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2547.g101897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101898 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101898 ⟨trivial, a101897, trivial⟩

theorem a101899 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101899 ⟨trivial, a101898, trivial⟩

theorem a101900 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2547.g101900 ⟨trivial, a101899, trivial, a101896, trivial⟩

theorem a101901 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2547.g101901 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101902 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101902 ⟨trivial, a101901, trivial⟩

theorem a101903 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101903 ⟨trivial, a101902, trivial⟩

theorem a101904 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2547.g101904 ⟨trivial, a101903, a101900, trivial, trivial⟩

theorem a101905 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2547.g101905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101906 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2547.g101906 ⟨a101905, a101904, a101895, trivial, trivial, a101892, trivial⟩

theorem a101907 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2547.g101907 ⟨a101906, trivial, trivial⟩

theorem a101908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2547.g101908 ⟨trivial, trivial, trivial⟩

theorem a101909 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101909 ⟨trivial, a101908, trivial⟩

theorem a101910 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2547.g101910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2547.g101911 ⟨a101910, a101909, trivial, trivial⟩

theorem a101912 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2547.g101912 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101913 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2547.g101913 ⟨trivial, trivial, trivial, a101912, trivial, trivial⟩

theorem a101914 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2547.g101914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101915 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2547.g101915 ⟨a101914, trivial, trivial⟩

theorem a101916 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2547.g101916 ⟨trivial, a101915, trivial⟩

theorem a101917 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2547.g101917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101918 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2547.g101918 ⟨a101917, a101916, trivial, a101913, trivial, trivial, a101911, trivial⟩

theorem a101919 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2547.g101919 ⟨a101918, a101907, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
