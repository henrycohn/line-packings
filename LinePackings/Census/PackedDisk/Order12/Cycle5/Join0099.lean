module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0396
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0397
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0398
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0399
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0098

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a15840 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0396.g15840 ⟨a15839, trivial, trivial⟩

theorem a15841 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0396.g15841 ⟨trivial, trivial, trivial, trivial⟩

theorem a15842 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0396.g15842 ⟨trivial, trivial, trivial⟩

theorem a15843 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15843 ⟨trivial, a15842, trivial⟩

theorem a15844 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0396.g15844 ⟨trivial, a15843, trivial, trivial⟩

theorem a15845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0396.g15845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15846 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0396.g15846 ⟨a15845, trivial, trivial⟩

theorem a15847 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15847 ⟨trivial, a15846, trivial⟩

theorem a15848 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15848 ⟨trivial, a15847, trivial⟩

theorem a15849 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15849 ⟨trivial, a15848, trivial⟩

theorem a15850 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0396.g15850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15851 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 7 Block0396.g15851 ⟨a15850, a15849, a15844, a15841, trivial, trivial, trivial, trivial⟩

theorem a15852 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0396.g15852 ⟨a15851, trivial, trivial⟩

theorem a15853 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15853 ⟨trivial, a15852, trivial⟩

theorem a15854 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0396.g15854 ⟨trivial, trivial, trivial, trivial⟩

theorem a15855 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15855 ⟨trivial, a15854, trivial⟩

theorem a15856 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15856 ⟨trivial, a15855, trivial⟩

theorem a15857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15857 ⟨trivial, a15856, trivial⟩

theorem a15858 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15858 ⟨trivial, a15857, trivial⟩

theorem a15859 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0396.g15859 ⟨trivial, trivial, trivial⟩

theorem a15860 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0396.g15860 ⟨trivial, trivial, a15859, trivial⟩

theorem a15861 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15861 ⟨trivial, a15860, trivial⟩

theorem a15862 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0396.g15862 ⟨trivial, a15861, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15863 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0396.g15863 ⟨a15862, a15858, trivial, trivial⟩

theorem a15864 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0396.g15864 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15865 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0396.g15865 ⟨trivial, trivial, trivial⟩

theorem a15866 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15866 ⟨trivial, a15865, trivial⟩

theorem a15867 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15867 ⟨trivial, a15866, trivial⟩

theorem a15868 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15868 ⟨trivial, a15867, trivial⟩

theorem a15869 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0396.g15869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15870 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0396.g15870 ⟨a15869, a15868, trivial, trivial⟩

theorem a15871 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15871 ⟨trivial, a15870, trivial⟩

theorem a15872 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0396.g15872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15873 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0396.g15873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a15872, trivial⟩

theorem a15874 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0396.g15874 ⟨a15873, a15871, trivial, a15864, trivial, trivial, a15863, trivial⟩

theorem a15875 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0396.g15875 ⟨a15874, a15853, a15840, trivial⟩

theorem a15876 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0396.g15876 ⟨trivial, trivial, trivial⟩

theorem a15877 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0396.g15877 ⟨trivial, a15876, trivial⟩

theorem a15878 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0396.g15878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15879 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0396.g15879 ⟨a15878, trivial, trivial, trivial, trivial, trivial⟩

theorem a15880 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0397.g15880 ⟨a15879, a15877, trivial⟩

theorem a15881 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0397.g15881 ⟨trivial, a15880, trivial⟩

theorem a15882 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0397.g15882 ⟨trivial, trivial, trivial⟩

theorem a15883 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0397.g15883 ⟨trivial, trivial, trivial, trivial⟩

theorem a15884 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0397.g15884 ⟨trivial, a15883, trivial⟩

theorem a15885 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0397.g15885 ⟨trivial, a15884, trivial, trivial, trivial, a15882, trivial⟩

theorem a15886 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0397.g15886 ⟨a15885, a15881, trivial, trivial⟩

theorem a15887 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0397.g15887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15888 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0397.g15888 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15889 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0397.g15889 ⟨trivial, a15888, trivial⟩

theorem a15890 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0397.g15890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15891 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0397.g15891 ⟨a15890, a15889, trivial, trivial, a15887, trivial⟩

theorem a15892 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0397.g15892 ⟨a15891, a15886, trivial⟩

theorem a15893 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0397.g15893 ⟨trivial, trivial, trivial⟩

theorem a15894 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0397.g15894 ⟨trivial, a15893, trivial⟩

theorem a15895 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0397.g15895 ⟨a15894, trivial⟩

theorem a15896 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0397.g15896 ⟨trivial, trivial, trivial⟩

theorem a15897 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0397.g15897 ⟨trivial, trivial, trivial⟩

theorem a15898 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0397.g15898 ⟨trivial, a15897, trivial⟩

theorem a15899 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0397.g15899 ⟨trivial, a15898, a15896, trivial⟩

theorem a15900 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0397.g15900 ⟨a15899, a15895, a15892, trivial⟩

theorem a15901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0397.g15901 ⟨trivial, trivial, trivial, trivial⟩

theorem a15902 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0397.g15902 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15903 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0397.g15903 ⟨a15902, trivial, a15901, trivial⟩

theorem a15904 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0397.g15904 ⟨trivial, trivial, trivial⟩

theorem a15905 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0397.g15905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15906 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0397.g15906 ⟨a15905, a15904, trivial, trivial, trivial⟩

theorem a15907 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0397.g15907 ⟨a15906, a15903, trivial⟩

theorem a15908 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0397.g15908 ⟨trivial, trivial, trivial, trivial⟩

theorem a15909 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0397.g15909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15910 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0397.g15910 ⟨a15909, a15908, trivial⟩

theorem a15911 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0397.g15911 ⟨trivial, trivial, trivial, trivial⟩

theorem a15912 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0397.g15912 ⟨trivial, trivial, a15911, trivial, trivial, trivial, trivial, trivial⟩

theorem a15913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0397.g15913 ⟨a15912, trivial, trivial, a15910, trivial⟩

theorem a15914 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0397.g15914 ⟨a15913, a15907, trivial⟩

theorem a15915 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0397.g15915 ⟨trivial, trivial, trivial, trivial⟩

theorem a15916 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0397.g15916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15917 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0397.g15917 ⟨a15916, a15915, trivial⟩

theorem a15918 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0397.g15918 ⟨trivial, trivial, trivial⟩

theorem a15919 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0397.g15919 ⟨trivial, a15918, trivial⟩

theorem a15920 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0398.g15920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15921 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0398.g15921 ⟨a15920, a15919, a15917, trivial⟩

theorem a15922 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0398.g15922 ⟨trivial, trivial, trivial⟩

theorem a15923 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0398.g15923 ⟨trivial, a15922, trivial⟩

theorem a15924 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0398.g15924 ⟨trivial, a15923, trivial⟩

theorem a15925 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0398.g15925 ⟨trivial, trivial, trivial, trivial⟩

theorem a15926 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0398.g15926 ⟨trivial, trivial, trivial, a15925, trivial⟩

theorem a15927 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0398.g15927 ⟨trivial, trivial, trivial⟩

theorem a15928 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0398.g15928 ⟨trivial, trivial, a15927, trivial⟩

theorem a15929 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0398.g15929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15930 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 110 Block0398.g15930 ⟨a15929, trivial, trivial, a15928, trivial, trivial, trivial, a15926, trivial⟩

theorem a15931 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0398.g15931 ⟨a15930, a15924, trivial, trivial, a15921, trivial⟩

theorem a15932 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0398.g15932 ⟨a15931, a15914, trivial⟩

theorem a15933 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0398.g15933 ⟨trivial, trivial, trivial⟩

theorem a15934 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0398.g15934 ⟨trivial, a15933, trivial⟩

theorem a15935 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0398.g15935 ⟨a15934, a15932, trivial⟩

theorem a15936 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0398.g15936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15937 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0398.g15937 ⟨trivial, trivial, a15936, trivial⟩

theorem a15938 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0398.g15938 ⟨trivial, trivial, a15937, trivial⟩

theorem a15939 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0398.g15939 ⟨trivial, a15938, trivial⟩

theorem a15940 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0398.g15940 ⟨trivial, a15939, trivial⟩

theorem a15941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0398.g15941 ⟨trivial, trivial, trivial, trivial⟩

theorem a15942 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0398.g15942 ⟨trivial, trivial, trivial, trivial, trivial, a15941, trivial⟩

theorem a15943 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0398.g15943 ⟨a15942, a15940, trivial⟩

theorem a15944 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0398.g15944 ⟨trivial, trivial, trivial, trivial⟩

theorem a15945 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0398.g15945 ⟨trivial, trivial, trivial, trivial⟩

theorem a15946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0398.g15946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0398.g15947 ⟨a15946, a15945, trivial⟩

theorem a15948 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0398.g15948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15949 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0398.g15949 ⟨a15948, a15947, trivial⟩

theorem a15950 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0398.g15950 ⟨trivial, trivial, trivial⟩

theorem a15951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0398.g15951 ⟨trivial, a15950, trivial⟩

theorem a15952 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0398.g15952 ⟨trivial, a15951, trivial⟩

theorem a15953 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0398.g15953 ⟨trivial, trivial, trivial, trivial⟩

theorem a15954 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0398.g15954 ⟨trivial, trivial, trivial, trivial, trivial, a15953, trivial⟩

theorem a15955 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0398.g15955 ⟨a15954, a15952, a15949, trivial⟩

theorem a15956 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0398.g15956 ⟨trivial, a15955, trivial⟩

theorem a15957 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0398.g15957 ⟨trivial, trivial, trivial, trivial⟩

theorem a15958 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0398.g15958 ⟨trivial, trivial, trivial, trivial⟩

theorem a15959 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0398.g15959 ⟨trivial, trivial, trivial, a15958, trivial⟩

theorem a15960 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15960 ⟨trivial, a15959, trivial⟩

theorem a15961 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0399.g15961 ⟨trivial, a15960, trivial, trivial, trivial, trivial, trivial, a15957, trivial⟩

theorem a15962 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0399.g15962 ⟨a15961, a15956, trivial, a15944, trivial, trivial, a15943, trivial⟩

theorem a15963 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0399.g15963 ⟨a15962, a15935, trivial, trivial⟩

theorem a15964 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0399.g15964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15965 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0399.g15965 ⟨a15964, trivial, trivial, trivial, trivial⟩

theorem a15966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0399.g15966 ⟨a15965, trivial, trivial⟩

theorem a15967 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0399.g15967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15968 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0399.g15968 ⟨a15967, trivial, trivial, trivial, trivial⟩

theorem a15969 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0399.g15969 ⟨a15968, a15966, trivial⟩

theorem a15970 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0399.g15970 ⟨trivial, trivial, trivial, trivial⟩

theorem a15971 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0399.g15971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15972 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0399.g15972 ⟨a15971, trivial, trivial, trivial, a15970, trivial⟩

theorem a15973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0399.g15973 ⟨a15972, a15969, trivial⟩

theorem a15974 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15974 ⟨trivial, a15973, trivial⟩

theorem a15975 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0399.g15975 ⟨trivial, trivial, trivial, trivial⟩

theorem a15976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0399.g15976 ⟨trivial, trivial, trivial⟩

theorem a15977 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15977 ⟨trivial, a15976, trivial⟩

theorem a15978 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15978 ⟨trivial, a15977, trivial⟩

theorem a15979 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15979 ⟨trivial, a15978, trivial⟩

theorem a15980 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0399.g15980 ⟨trivial, trivial, trivial⟩

theorem a15981 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15981 ⟨trivial, a15980, trivial⟩

theorem a15982 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15982 ⟨trivial, a15981, trivial⟩

theorem a15983 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0399.g15983 ⟨trivial, trivial, trivial⟩

theorem a15984 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15984 ⟨trivial, a15983, trivial⟩

theorem a15985 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0399.g15985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15986 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0399.g15986 ⟨a15985, trivial, a15984, trivial⟩

theorem a15987 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15987 ⟨trivial, a15986, trivial⟩

theorem a15988 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0399.g15988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15989 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0399.g15989 ⟨a15988, a15987, a15982, a15979, trivial, trivial, a15975, trivial⟩

theorem a15990 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0399.g15990 ⟨a15989, a15974, trivial, trivial⟩

theorem a15991 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15991 ⟨trivial, a15990, trivial⟩

theorem a15992 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0399.g15992 ⟨trivial, trivial, trivial⟩

theorem a15993 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15993 ⟨trivial, a15992, trivial⟩

theorem a15994 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0399.g15994 ⟨trivial, a15993, trivial, trivial, trivial⟩

theorem a15995 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0399.g15995 ⟨trivial, trivial, trivial, trivial⟩

theorem a15996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15996 ⟨trivial, a15995, trivial⟩

theorem a15997 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0399.g15997 ⟨trivial, a15996, trivial⟩

theorem a15998 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0399.g15998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15999 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0399.g15999 ⟨a15998, a15997, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
