module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1720
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1721
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1722
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1723
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0428
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0429

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a68800 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68800 ⟨trivial, a68799, trivial⟩

theorem a68801 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1720.g68801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68802 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1720.g68802 ⟨a68801, a68800, trivial, trivial, trivial, a68795, trivial⟩

theorem a68803 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1720.g68803 ⟨a68802, a68794, a68782, trivial⟩

theorem a68804 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68804 ⟨trivial, a68803, trivial⟩

theorem a68805 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1720.g68805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68806 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1720.g68806 ⟨trivial, trivial, trivial, trivial, a68805, trivial⟩

theorem a68807 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1720.g68807 ⟨trivial, trivial, trivial, trivial⟩

theorem a68808 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1720.g68808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68809 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1720.g68809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68810 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68810 ⟨trivial, a68809, trivial⟩

theorem a68811 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1720.g68811 ⟨trivial, a68810, a68808, trivial⟩

theorem a68812 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1720.g68812 ⟨a68811, trivial⟩

theorem a68813 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1720.g68813 ⟨trivial, a68812, trivial, a68807, trivial⟩

theorem a68814 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1720.g68814 ⟨trivial, trivial, trivial, trivial⟩

theorem a68815 : GoodAt (mkPar 12 5) tab12 [2, 5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68815 ⟨trivial, a68814, trivial⟩

theorem a68816 : GoodAt (mkPar 12 5) tab12 [5, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1720.g68816 ⟨trivial, a68815, trivial, a68813, trivial⟩

theorem a68817 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1720.g68817 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68818 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 6, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1720.g68818 ⟨trivial, trivial, trivial, trivial⟩

theorem a68819 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 6, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68819 ⟨trivial, a68818, trivial⟩

theorem a68820 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1720.g68820 ⟨trivial, a68819, trivial, trivial, trivial⟩

theorem a68821 : GoodAt (mkPar 12 5) tab12 [2, 6, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68821 ⟨trivial, a68820, trivial⟩

theorem a68822 : GoodAt (mkPar 12 5) tab12 [6, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1720.g68822 ⟨trivial, a68821, trivial, a68817, trivial⟩

theorem a68823 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1720.g68823 ⟨trivial, trivial, trivial, trivial⟩

theorem a68824 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68824 ⟨trivial, a68823, trivial⟩

theorem a68825 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1720.g68825 ⟨trivial, a68824, trivial, trivial⟩

theorem a68826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1720.g68826 ⟨trivial, trivial, trivial, trivial⟩

theorem a68827 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1720.g68827 ⟨trivial, a68826, trivial, trivial⟩

theorem a68828 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1720.g68828 ⟨trivial, trivial, a68827, trivial⟩

theorem a68829 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68829 ⟨trivial, a68828, trivial⟩

theorem a68830 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1720.g68830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68831 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1720.g68831 ⟨a68830, a68829, trivial, a68825, trivial⟩

theorem a68832 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1720.g68832 ⟨trivial, a68831, trivial⟩

theorem a68833 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1720.g68833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68834 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1720.g68834 ⟨a68833, trivial⟩

theorem a68835 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block1720.g68835 ⟨a68834, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68836 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block1720.g68836 ⟨a68835, a68832, trivial, a68822, a68816, trivial, trivial, trivial, trivial, a68806, trivial⟩

theorem a68837 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block1720.g68837 ⟨a68836, a68804, trivial, a68772, a68760, trivial, trivial, trivial, a68744, trivial⟩

theorem a68838 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1720.g68838 ⟨a68837, a68719, a68619, trivial, trivial, a68592, trivial⟩

theorem a68839 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1720.g68839 ⟨a68838, a68522, trivial⟩

theorem a68840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1721.g68840 ⟨trivial, trivial, trivial, trivial⟩

theorem a68841 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1721.g68841 ⟨trivial, a68840, trivial⟩

theorem a68842 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1721.g68842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68843 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1721.g68843 ⟨a68842, a68841, trivial, trivial⟩

theorem a68844 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1721.g68844 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68845 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1721.g68845 ⟨a68844, a68843, trivial⟩

theorem a68846 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1721.g68846 ⟨a68845, trivial⟩

theorem a68847 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1721.g68847 ⟨trivial, a68846, trivial, trivial⟩

theorem a68848 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1721.g68848 ⟨a68847, trivial⟩

theorem a68849 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1721.g68849 ⟨a68848, trivial⟩

theorem a68850 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1721.g68850 ⟨trivial, trivial, trivial, trivial⟩

theorem a68851 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1721.g68851 ⟨trivial, a68850, trivial⟩

theorem a68852 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1721.g68852 ⟨trivial, a68851, trivial, trivial, trivial⟩

theorem a68853 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1721.g68853 ⟨a68852, trivial, trivial⟩

theorem a68854 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1721.g68854 ⟨a68853, a68849, trivial⟩

theorem a68855 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1721.g68855 ⟨trivial, trivial, trivial, trivial⟩

theorem a68856 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1721.g68856 ⟨trivial, a68855, trivial⟩

theorem a68857 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1721.g68857 ⟨trivial, a68856, trivial, trivial, trivial, trivial⟩

theorem a68858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1721.g68858 ⟨a68857, trivial, trivial, trivial, trivial⟩

theorem a68859 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1721.g68859 ⟨a68858, a68854, trivial⟩

theorem a68860 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1721.g68860 ⟨trivial, trivial, trivial⟩

theorem a68861 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1721.g68861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68862 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1721.g68862 ⟨a68861, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68863 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1721.g68863 ⟨a68862, trivial, a68860, trivial⟩

theorem a68864 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1721.g68864 ⟨trivial, trivial, trivial, trivial⟩

theorem a68865 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1721.g68865 ⟨a68864, trivial, trivial⟩

theorem a68866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1721.g68866 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68867 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1721.g68867 ⟨a68866, a68865, trivial⟩

theorem a68868 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1721.g68868 ⟨trivial, trivial, trivial, trivial⟩

theorem a68869 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1721.g68869 ⟨trivial, a68868, trivial⟩

theorem a68870 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1721.g68870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68871 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1721.g68871 ⟨a68870, a68869, trivial, trivial, trivial, trivial⟩

theorem a68872 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1721.g68872 ⟨a68871, a68867, trivial⟩

theorem a68873 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1721.g68873 ⟨trivial, a68872, trivial⟩

theorem a68874 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1721.g68874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68875 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1721.g68875 ⟨trivial, trivial, trivial, trivial⟩

theorem a68876 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1721.g68876 ⟨trivial, a68875, trivial⟩

theorem a68877 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1721.g68877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68878 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1721.g68878 ⟨trivial, a68877, trivial⟩

theorem a68879 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1721.g68879 ⟨trivial, a68878, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68880 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1722.g68880 ⟨a68879, a68876, trivial, trivial, trivial, trivial, a68874, trivial⟩

theorem a68881 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1722.g68881 ⟨a68880, a68873, trivial, trivial, a68863, trivial⟩

theorem a68882 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1722.g68882 ⟨a68881, a68859, trivial⟩

theorem a68883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68883 ⟨trivial, trivial, trivial⟩

theorem a68884 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1722.g68884 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1722.g68885 ⟨a68884, a68883, trivial⟩

theorem a68886 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1722.g68886 ⟨trivial, a68885, trivial⟩

theorem a68887 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1722.g68887 ⟨a68886, trivial⟩

theorem a68888 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68888 ⟨trivial, trivial, trivial⟩

theorem a68889 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1722.g68889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68890 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1722.g68890 ⟨a68889, a68888, trivial⟩

theorem a68891 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68891 ⟨trivial, trivial, trivial⟩

theorem a68892 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68892 ⟨trivial, trivial, trivial⟩

theorem a68893 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1722.g68893 ⟨trivial, a68892, trivial⟩

theorem a68894 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1722.g68894 ⟨trivial, a68893, trivial, trivial, trivial, trivial⟩

theorem a68895 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1722.g68895 ⟨a68894, a68891, trivial⟩

theorem a68896 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1722.g68896 ⟨trivial, a68895, trivial⟩

theorem a68897 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1722.g68897 ⟨trivial, a68896, a68890, trivial⟩

theorem a68898 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1722.g68898 ⟨a68897, a68887, a68882, trivial⟩

theorem a68899 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68899 ⟨trivial, trivial, trivial⟩

theorem a68900 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1722.g68900 ⟨trivial, a68899, trivial⟩

theorem a68901 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68901 ⟨trivial, trivial, trivial⟩

theorem a68902 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1722.g68902 ⟨trivial, trivial, trivial, trivial, a68901, trivial⟩

theorem a68903 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1722.g68903 ⟨a68902, a68900, trivial, trivial⟩

theorem a68904 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68904 ⟨trivial, trivial, trivial⟩

theorem a68905 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1722.g68905 ⟨trivial, a68904, trivial⟩

theorem a68906 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1722.g68906 ⟨trivial, a68905, trivial, trivial, trivial⟩

theorem a68907 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1722.g68907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1722.g68908 ⟨a68907, trivial, trivial, trivial, a68906, trivial⟩

theorem a68909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1722.g68909 ⟨a68908, a68903, trivial⟩

theorem a68910 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1722.g68910 ⟨a68909, trivial⟩

theorem a68911 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68911 ⟨trivial, trivial, trivial⟩

theorem a68912 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68912 ⟨trivial, trivial, trivial⟩

theorem a68913 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1722.g68913 ⟨trivial, trivial, trivial, trivial, a68912, trivial⟩

theorem a68914 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1722.g68914 ⟨a68913, a68911, trivial, trivial⟩

theorem a68915 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1722.g68915 ⟨trivial, trivial, trivial⟩

theorem a68916 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1722.g68916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68917 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1722.g68917 ⟨a68916, a68915, trivial, trivial, trivial⟩

theorem a68918 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1722.g68918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68919 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1722.g68919 ⟨trivial, a68918, trivial⟩

theorem a68920 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1723.g68920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68921 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1723.g68921 ⟨a68920, a68919, trivial, trivial, a68917, trivial⟩

theorem a68922 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1723.g68922 ⟨a68921, a68914, trivial⟩

theorem a68923 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1723.g68923 ⟨a68922, trivial⟩

theorem a68924 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1723.g68924 ⟨trivial, trivial, trivial, trivial⟩

theorem a68925 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1723.g68925 ⟨trivial, a68924, trivial⟩

theorem a68926 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1723.g68926 ⟨a68925, trivial⟩

theorem a68927 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1723.g68927 ⟨a68926, a68923, a68910, trivial⟩

theorem a68928 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1723.g68928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68929 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1723.g68929 ⟨a68928, trivial, trivial, trivial⟩

theorem a68930 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1723.g68930 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68931 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1723.g68931 ⟨a68930, a68929, trivial⟩

theorem a68932 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1723.g68932 ⟨a68931, trivial⟩

theorem a68933 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1723.g68933 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68934 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1723.g68934 ⟨trivial, trivial, trivial, trivial⟩

theorem a68935 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1723.g68935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68936 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block1723.g68936 ⟨a68935, trivial, trivial, trivial, trivial, a68934, trivial⟩

theorem a68937 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1723.g68937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68938 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1723.g68938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a68937, trivial⟩

theorem a68939 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1723.g68939 ⟨a68938, trivial, trivial, a68936, trivial⟩

theorem a68940 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1723.g68940 ⟨trivial, a68939, trivial⟩

theorem a68941 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1723.g68941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68942 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1723.g68942 ⟨trivial, trivial, trivial, a68941, trivial⟩

theorem a68943 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1723.g68943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68944 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1723.g68944 ⟨trivial, trivial, trivial, trivial, a68943, trivial⟩

theorem a68945 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1723.g68945 ⟨trivial, a68944, trivial⟩

theorem a68946 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1723.g68946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68947 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1723.g68947 ⟨a68946, a68945, trivial, trivial, trivial, trivial, a68942, trivial⟩

theorem a68948 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1723.g68948 ⟨a68947, a68940, a68933, trivial, trivial⟩

theorem a68949 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1723.g68949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68950 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1723.g68950 ⟨trivial, trivial, trivial, a68949, trivial⟩

theorem a68951 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1723.g68951 ⟨trivial, a68950, trivial⟩

theorem a68952 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1723.g68952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1723.g68953 ⟨a68952, a68951, trivial, trivial, trivial, trivial⟩

theorem a68954 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1723.g68954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68955 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1723.g68955 ⟨trivial, a68954, trivial⟩

theorem a68956 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1723.g68956 ⟨trivial, a68955, trivial, trivial, trivial, trivial⟩

theorem a68957 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1723.g68957 ⟨trivial, a68956, trivial⟩

theorem a68958 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1723.g68958 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68959 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1723.g68959 ⟨a68958, a68957, trivial, trivial, trivial, a68953, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
