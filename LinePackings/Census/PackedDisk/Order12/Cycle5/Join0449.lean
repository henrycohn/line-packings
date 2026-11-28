module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1796
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1797
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1798
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1799
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0448

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a71840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1796.g71840 ⟨a71839, a71838, trivial⟩

theorem a71841 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1796.g71841 ⟨trivial, a71840, trivial⟩

theorem a71842 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1796.g71842 ⟨trivial, trivial, trivial, trivial⟩

theorem a71843 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1796.g71843 ⟨trivial, trivial, a71842, trivial⟩

theorem a71844 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1796.g71844 ⟨trivial, a71843, trivial⟩

theorem a71845 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1796.g71845 ⟨trivial, a71844, trivial, trivial, trivial, trivial, trivial⟩

theorem a71846 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1796.g71846 ⟨a71845, a71841, trivial, trivial⟩

theorem a71847 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1796.g71847 ⟨trivial, trivial, trivial⟩

theorem a71848 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1796.g71848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71849 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1796.g71849 ⟨a71848, a71847, trivial, trivial⟩

theorem a71850 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1796.g71850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71851 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1796.g71851 ⟨trivial, trivial, trivial, trivial, trivial, a71850, trivial⟩

theorem a71852 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1796.g71852 ⟨a71851, trivial, a71849, trivial⟩

theorem a71853 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1796.g71853 ⟨trivial, a71852, trivial⟩

theorem a71854 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1796.g71854 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71855 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1796.g71855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71856 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1796.g71856 ⟨trivial, a71855, trivial⟩

theorem a71857 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1796.g71857 ⟨trivial, a71856, trivial, trivial, trivial, a71854, trivial⟩

theorem a71858 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1796.g71858 ⟨a71857, a71853, trivial, trivial⟩

theorem a71859 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1796.g71859 ⟨a71858, trivial⟩

theorem a71860 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1796.g71860 ⟨trivial, trivial, trivial, trivial⟩

theorem a71861 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1796.g71861 ⟨trivial, a71860, trivial, trivial⟩

theorem a71862 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1796.g71862 ⟨trivial, trivial, a71861, trivial⟩

theorem a71863 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1796.g71863 ⟨trivial, a71862, trivial⟩

theorem a71864 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1796.g71864 ⟨trivial, a71863, trivial, trivial, trivial⟩

theorem a71865 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1796.g71865 ⟨a71864, trivial⟩

theorem a71866 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1796.g71866 ⟨a71865, a71859, trivial, trivial, a71846, trivial⟩

theorem a71867 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1796.g71867 ⟨a71866, a71834, trivial, a71779, trivial⟩

theorem a71868 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1796.g71868 ⟨a71867, trivial, trivial⟩

theorem a71869 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1796.g71869 ⟨a71868, a71763, trivial⟩

theorem a71870 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1796.g71870 ⟨trivial, trivial, trivial, trivial⟩

theorem a71871 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1796.g71871 ⟨trivial, a71870, trivial⟩

theorem a71872 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1796.g71872 ⟨trivial, a71871, trivial⟩

theorem a71873 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1796.g71873 ⟨trivial, trivial, trivial, trivial⟩

theorem a71874 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1796.g71874 ⟨trivial, a71873, trivial⟩

theorem a71875 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1796.g71875 ⟨trivial, a71874, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71876 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1796.g71876 ⟨a71875, a71872, trivial, trivial, trivial, trivial, trivial⟩

theorem a71877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1796.g71877 ⟨a71876, trivial, trivial, trivial⟩

theorem a71878 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1796.g71878 ⟨a71877, trivial, trivial⟩

theorem a71879 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1796.g71879 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71880 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1797.g71880 ⟨a71879, trivial, trivial, trivial⟩

theorem a71881 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1797.g71881 ⟨trivial, trivial, trivial, trivial⟩

theorem a71882 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1797.g71882 ⟨trivial, a71881, trivial⟩

theorem a71883 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1797.g71883 ⟨trivial, a71882, trivial⟩

theorem a71884 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1797.g71884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71885 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1797.g71885 ⟨a71884, a71883, trivial, trivial, trivial, trivial⟩

theorem a71886 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1797.g71886 ⟨a71885, trivial, trivial⟩

theorem a71887 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1797.g71887 ⟨trivial, a71886, trivial⟩

theorem a71888 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1797.g71888 ⟨trivial, trivial, trivial, trivial⟩

theorem a71889 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1797.g71889 ⟨trivial, a71888, trivial⟩

theorem a71890 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1797.g71890 ⟨trivial, a71889, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71891 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1797.g71891 ⟨a71890, a71887, trivial, trivial, a71880, trivial⟩

theorem a71892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1797.g71892 ⟨a71891, a71878, trivial⟩

theorem a71893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1797.g71893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71894 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1797.g71894 ⟨a71893, trivial, trivial⟩

theorem a71895 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1797.g71895 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1797.g71896 ⟨a71895, trivial, trivial⟩

theorem a71897 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1797.g71897 ⟨trivial, a71896, trivial⟩

theorem a71898 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1797.g71898 ⟨trivial, trivial, trivial, trivial⟩

theorem a71899 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1797.g71899 ⟨trivial, a71898, trivial⟩

theorem a71900 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1797.g71900 ⟨trivial, a71899, trivial, trivial, trivial, trivial, trivial⟩

theorem a71901 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1797.g71901 ⟨a71900, a71897, a71894, trivial⟩

theorem a71902 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1797.g71902 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71903 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1797.g71903 ⟨a71902, trivial, trivial⟩

theorem a71904 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1797.g71904 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71905 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1797.g71905 ⟨a71904, a71903, trivial⟩

theorem a71906 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1797.g71906 ⟨a71905, trivial⟩

theorem a71907 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1797.g71907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71908 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1797.g71908 ⟨a71907, trivial, trivial, trivial⟩

theorem a71909 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1797.g71909 ⟨trivial, a71908, trivial⟩

theorem a71910 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1797.g71910 ⟨trivial, a71909, trivial, trivial, trivial⟩

theorem a71911 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1797.g71911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71912 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1797.g71912 ⟨a71911, trivial, trivial, trivial, trivial⟩

theorem a71913 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1797.g71913 ⟨trivial, trivial, trivial, trivial⟩

theorem a71914 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1797.g71914 ⟨trivial, trivial, trivial, trivial⟩

theorem a71915 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1797.g71915 ⟨trivial, a71914, trivial⟩

theorem a71916 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1797.g71916 ⟨trivial, a71915, a71913, trivial⟩

theorem a71917 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1797.g71917 ⟨trivial, trivial, trivial, trivial⟩

theorem a71918 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1797.g71918 ⟨trivial, trivial, a71917, trivial, trivial, trivial, trivial, trivial⟩

theorem a71919 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1797.g71919 ⟨a71918, trivial, a71916, trivial, trivial⟩

theorem a71920 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71920 ⟨trivial, a71919, trivial⟩

theorem a71921 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1798.g71921 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71922 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1798.g71922 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71923 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71923 ⟨trivial, a71922, trivial⟩

theorem a71924 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1798.g71924 ⟨trivial, a71923, trivial, trivial, trivial, trivial, a71921, trivial⟩

theorem a71925 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1798.g71925 ⟨a71924, a71920, trivial, a71912, trivial⟩

theorem a71926 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1798.g71926 ⟨a71925, trivial⟩

theorem a71927 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71927 ⟨trivial, a71926, trivial⟩

theorem a71928 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1798.g71928 ⟨trivial, trivial, trivial, trivial⟩

theorem a71929 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71929 ⟨trivial, a71928, trivial⟩

theorem a71930 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1798.g71930 ⟨trivial, a71929, trivial, trivial⟩

theorem a71931 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1798.g71931 ⟨a71930, trivial⟩

theorem a71932 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1798.g71932 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71933 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71933 ⟨trivial, a71932, trivial⟩

theorem a71934 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1798.g71934 ⟨trivial, a71933, trivial, trivial, trivial⟩

theorem a71935 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1798.g71935 ⟨a71934, trivial⟩

theorem a71936 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1798.g71936 ⟨trivial, a71935, trivial, trivial, trivial, trivial, trivial⟩

theorem a71937 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1798.g71937 ⟨a71936, a71931, a71927, trivial, trivial, a71910, trivial⟩

theorem a71938 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1798.g71938 ⟨a71937, a71906, trivial, trivial, a71901, trivial⟩

theorem a71939 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1798.g71939 ⟨a71938, trivial, trivial, a71892, trivial⟩

theorem a71940 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1798.g71940 ⟨a71939, a71869, trivial⟩

theorem a71941 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1798.g71941 ⟨trivial, trivial, trivial⟩

theorem a71942 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71942 ⟨trivial, a71941, trivial⟩

theorem a71943 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71943 ⟨trivial, a71942, trivial⟩

theorem a71944 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1798.g71944 ⟨trivial, trivial, trivial⟩

theorem a71945 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1798.g71945 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71946 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1798.g71946 ⟨a71945, a71944, trivial⟩

theorem a71947 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1798.g71947 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71948 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1798.g71948 ⟨a71947, a71946, trivial⟩

theorem a71949 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71949 ⟨trivial, a71948, trivial⟩

theorem a71950 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1798.g71950 ⟨trivial, trivial, trivial, trivial⟩

theorem a71951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1798.g71951 ⟨trivial, trivial, trivial, trivial⟩

theorem a71952 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1798.g71952 ⟨trivial, a71951, trivial⟩

theorem a71953 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1798.g71953 ⟨trivial, a71952, a71950, trivial⟩

theorem a71954 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1798.g71954 ⟨a71953, trivial⟩

theorem a71955 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1798.g71955 ⟨trivial, a71954, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71956 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1798.g71956 ⟨a71955, a71949, trivial, trivial, a71943, trivial⟩

theorem a71957 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1798.g71957 ⟨a71956, trivial, trivial⟩

theorem a71958 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1798.g71958 ⟨a71957, trivial, trivial⟩

theorem a71959 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1798.g71959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71960 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1799.g71960 ⟨a71959, trivial, trivial⟩

theorem a71961 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71961 ⟨trivial, a71960, trivial⟩

theorem a71962 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71962 ⟨trivial, a71961, trivial⟩

theorem a71963 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1799.g71963 ⟨trivial, trivial, a71962, trivial⟩

theorem a71964 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1799.g71964 ⟨trivial, trivial, trivial⟩

theorem a71965 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71965 ⟨trivial, a71964, trivial⟩

theorem a71966 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71966 ⟨trivial, a71965, trivial⟩

theorem a71967 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1799.g71967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71968 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1799.g71968 ⟨a71967, a71966, trivial, trivial, a71963, trivial⟩

theorem a71969 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1799.g71969 ⟨a71968, trivial, trivial⟩

theorem a71970 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1799.g71970 ⟨trivial, trivial, trivial⟩

theorem a71971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1799.g71971 ⟨trivial, trivial, a71970, trivial⟩

theorem a71972 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1799.g71972 ⟨trivial, trivial, trivial⟩

theorem a71973 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71973 ⟨trivial, a71972, trivial⟩

theorem a71974 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1799.g71974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71975 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1799.g71975 ⟨a71974, a71973, trivial, trivial, a71971, trivial⟩

theorem a71976 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1799.g71976 ⟨a71975, trivial, trivial⟩

theorem a71977 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71977 ⟨trivial, a71976, trivial⟩

theorem a71978 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1799.g71978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71979 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1799.g71979 ⟨a71978, trivial, trivial⟩

theorem a71980 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71980 ⟨trivial, a71979, trivial⟩

theorem a71981 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71981 ⟨trivial, a71980, trivial⟩

theorem a71982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71982 ⟨trivial, a71981, trivial⟩

theorem a71983 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71983 ⟨trivial, a71982, trivial⟩

theorem a71984 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1799.g71984 ⟨trivial, a71983, trivial, trivial⟩

theorem a71985 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1799.g71985 ⟨trivial, trivial, trivial, trivial⟩

theorem a71986 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71986 ⟨trivial, a71985, trivial⟩

theorem a71987 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1799.g71987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71988 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1799.g71988 ⟨a71987, a71986, trivial, trivial⟩

theorem a71989 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1799.g71989 ⟨a71988, trivial⟩

theorem a71990 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1799.g71990 ⟨trivial, a71989, trivial, trivial⟩

theorem a71991 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71991 ⟨trivial, a71990, trivial⟩

theorem a71992 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1799.g71992 ⟨trivial, trivial, trivial, trivial⟩

theorem a71993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71993 ⟨trivial, a71992, trivial⟩

theorem a71994 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71994 ⟨trivial, a71993, trivial⟩

theorem a71995 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71995 ⟨trivial, a71994, trivial⟩

theorem a71996 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71996 ⟨trivial, a71995, trivial⟩

theorem a71997 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1799.g71997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71998 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1799.g71998 ⟨a71997, a71996, trivial, trivial⟩

theorem a71999 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1799.g71999 ⟨trivial, a71998, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
