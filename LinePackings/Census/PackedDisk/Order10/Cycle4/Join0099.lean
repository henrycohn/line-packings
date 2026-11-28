module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0396
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0397
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0398
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0399
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0098

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a15840 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0396.g15840 ⟨trivial, trivial, trivial, trivial, trivial, a15839, trivial⟩

theorem a15841 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0396.g15841 ⟨a15840, a15838, trivial⟩

theorem a15842 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0396.g15842 ⟨trivial, a15841, trivial⟩

theorem a15843 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0396.g15843 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15844 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0396.g15844 ⟨trivial, a15843, trivial⟩

theorem a15845 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0396.g15845 ⟨trivial, a15844, trivial⟩

theorem a15846 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0396.g15846 ⟨trivial, trivial, trivial⟩

theorem a15847 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0396.g15847 ⟨trivial, trivial, a15846, trivial⟩

theorem a15848 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0396.g15848 ⟨trivial, a15847, trivial⟩

theorem a15849 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0396.g15849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15850 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0396.g15850 ⟨a15849, a15848, trivial, trivial, trivial, trivial, a15845, trivial⟩

theorem a15851 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0396.g15851 ⟨a15850, a15842, a15831, trivial, trivial⟩

theorem a15852 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0396.g15852 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15853 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0396.g15853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15854 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0396.g15854 ⟨a15853, trivial, trivial, trivial⟩

theorem a15855 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0396.g15855 ⟨trivial, trivial, a15854, trivial⟩

theorem a15856 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0396.g15856 ⟨trivial, trivial, trivial⟩

theorem a15857 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0396.g15857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15858 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0396.g15858 ⟨a15857, trivial, trivial⟩

theorem a15859 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0396.g15859 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15860 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0396.g15860 ⟨a15859, a15858, trivial⟩

theorem a15861 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0396.g15861 ⟨trivial, a15860, trivial⟩

theorem a15862 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block0396.g15862 ⟨trivial, a15861, a15856, trivial⟩

theorem a15863 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0396.g15863 ⟨trivial, trivial, trivial, trivial⟩

theorem a15864 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0396.g15864 ⟨trivial, trivial, a15863, trivial⟩

theorem a15865 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0396.g15865 ⟨trivial, trivial, trivial, trivial⟩

theorem a15866 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0396.g15866 ⟨trivial, trivial, trivial, trivial, trivial, a15865, trivial⟩

theorem a15867 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0396.g15867 ⟨a15866, a15864, trivial⟩

theorem a15868 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0396.g15868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15869 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0396.g15869 ⟨a15868, a15867, trivial⟩

theorem a15870 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0396.g15870 ⟨trivial, a15869, trivial⟩

theorem a15871 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0396.g15871 ⟨trivial, trivial, trivial, trivial⟩

theorem a15872 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 3, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0396.g15872 ⟨trivial, trivial, trivial, trivial⟩

theorem a15873 : GoodAt (mkPar 10 4) tab10 [1, 5, 3, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0396.g15873 ⟨trivial, a15872, trivial⟩

theorem a15874 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0396.g15874 ⟨trivial, a15873, trivial, trivial⟩

theorem a15875 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0396.g15875 ⟨trivial, trivial, trivial, trivial⟩

theorem a15876 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0396.g15876 ⟨trivial, a15875, trivial⟩

theorem a15877 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0396.g15877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15878 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block0396.g15878 ⟨a15877, a15876, a15874, trivial, trivial, trivial, trivial, a15871, trivial⟩

theorem a15879 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0396.g15879 ⟨a15878, a15870, a15862, trivial, trivial⟩

theorem a15880 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0397.g15880 ⟨trivial, a15879, trivial⟩

theorem a15881 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0397.g15881 ⟨trivial, trivial, trivial⟩

theorem a15882 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0397.g15882 ⟨trivial, a15881, trivial⟩

theorem a15883 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0397.g15883 ⟨trivial, a15882, trivial⟩

theorem a15884 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0397.g15884 ⟨trivial, a15883, trivial, trivial, trivial, trivial⟩

theorem a15885 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0397.g15885 ⟨trivial, trivial, trivial⟩

theorem a15886 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0397.g15886 ⟨trivial, trivial, a15885, trivial⟩

theorem a15887 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0397.g15887 ⟨trivial, a15886, trivial⟩

theorem a15888 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0397.g15888 ⟨trivial, a15887, trivial, trivial, trivial, trivial⟩

theorem a15889 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0397.g15889 ⟨trivial, a15888, trivial⟩

theorem a15890 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block0397.g15890 ⟨trivial, a15889, trivial, trivial, trivial, trivial, trivial, a15884, trivial⟩

theorem a15891 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 0 Block0397.g15891 ⟨a15890, a15880, a15855, a15852, a15851, trivial⟩

theorem a15892 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0397.g15892 ⟨trivial, trivial, trivial, trivial⟩

theorem a15893 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0397.g15893 ⟨a15892, trivial⟩

theorem a15894 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0397.g15894 ⟨a15893, trivial⟩

theorem a15895 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0397.g15895 ⟨trivial, trivial, trivial, trivial⟩

theorem a15896 : GoodAt (mkPar 10 4) tab10 [3, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0397.g15896 ⟨a15895, a15894, trivial⟩

theorem a15897 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0397.g15897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15898 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0397.g15898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15899 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0397.g15899 ⟨a15898, trivial, trivial⟩

theorem a15900 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0397.g15900 ⟨trivial, trivial, a15899, trivial⟩

theorem a15901 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0397.g15901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15902 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0397.g15902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15903 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0397.g15903 ⟨a15902, trivial, a15901, trivial⟩

theorem a15904 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0397.g15904 ⟨trivial, trivial, trivial, trivial⟩

theorem a15905 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0397.g15905 ⟨trivial, trivial, trivial, trivial⟩

theorem a15906 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0397.g15906 ⟨trivial, a15905, trivial⟩

theorem a15907 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block0397.g15907 ⟨trivial, a15906, a15904, trivial⟩

theorem a15908 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0397.g15908 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15909 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0397.g15909 ⟨trivial, trivial, trivial, trivial⟩

theorem a15910 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0397.g15910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15911 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 46 Block0397.g15911 ⟨a15910, trivial, a15909, trivial, trivial, trivial, a15908, trivial⟩

theorem a15912 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0397.g15912 ⟨a15911, a15907, a15903, trivial⟩

theorem a15913 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0397.g15913 ⟨trivial, a15912, trivial⟩

theorem a15914 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0397.g15914 ⟨trivial, trivial, trivial, trivial⟩

theorem a15915 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0397.g15915 ⟨trivial, trivial, a15914, trivial⟩

theorem a15916 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0397.g15916 ⟨trivial, trivial, trivial, trivial⟩

theorem a15917 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0397.g15917 ⟨trivial, trivial, trivial, a15916, trivial⟩

theorem a15918 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0397.g15918 ⟨trivial, a15917, trivial⟩

theorem a15919 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0397.g15919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15920 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0398.g15920 ⟨a15919, a15918, trivial, trivial, trivial, trivial, a15915, trivial⟩

theorem a15921 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block0398.g15921 ⟨a15920, a15913, a15900, a15897, trivial, trivial⟩

theorem a15922 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0398.g15922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15923 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0398.g15923 ⟨trivial, trivial, a15922, trivial⟩

theorem a15924 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0398.g15924 ⟨trivial, trivial, trivial, trivial⟩

theorem a15925 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0398.g15925 ⟨trivial, trivial, trivial, trivial⟩

theorem a15926 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0398.g15926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15927 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0398.g15927 ⟨a15926, trivial, trivial, trivial⟩

theorem a15928 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0398.g15928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15929 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0398.g15929 ⟨trivial, trivial, trivial, trivial, trivial, a15928, trivial⟩

theorem a15930 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0398.g15930 ⟨a15929, trivial, a15927, trivial⟩

theorem a15931 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0398.g15931 ⟨trivial, a15930, trivial⟩

theorem a15932 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block0398.g15932 ⟨trivial, a15931, a15925, trivial⟩

theorem a15933 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0398.g15933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15934 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0398.g15934 ⟨a15933, trivial, trivial, trivial⟩

theorem a15935 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0398.g15935 ⟨trivial, trivial, trivial, trivial⟩

theorem a15936 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0398.g15936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15937 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0398.g15937 ⟨trivial, trivial, trivial, trivial⟩

theorem a15938 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0398.g15938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15939 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 46 Block0398.g15939 ⟨a15938, trivial, a15937, trivial, trivial, trivial, a15936, trivial⟩

theorem a15940 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0398.g15940 ⟨a15939, a15935, a15934, trivial⟩

theorem a15941 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0398.g15941 ⟨trivial, a15940, trivial⟩

theorem a15942 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0398.g15942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15943 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0398.g15943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15944 : GoodAt (mkPar 10 4) tab10 [1, 5, 4, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0398.g15944 ⟨trivial, a15943, trivial⟩

theorem a15945 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0398.g15945 ⟨trivial, a15944, trivial, trivial⟩

theorem a15946 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0398.g15946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15947 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0398.g15947 ⟨trivial, a15946, trivial⟩

theorem a15948 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0398.g15948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15949 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block0398.g15949 ⟨a15948, a15947, a15945, trivial, trivial, trivial, trivial, a15942, trivial⟩

theorem a15950 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block0398.g15950 ⟨a15949, a15941, a15932, a15924, trivial, trivial⟩

theorem a15951 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0398.g15951 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15952 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0398.g15952 ⟨trivial, a15951, trivial⟩

theorem a15953 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0398.g15953 ⟨a15952, a15950, trivial⟩

theorem a15954 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0398.g15954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15955 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0398.g15955 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15956 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0398.g15956 ⟨trivial, trivial, trivial, trivial⟩

theorem a15957 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0398.g15957 ⟨trivial, a15956, trivial⟩

theorem a15958 : GoodAt (mkPar 10 4) tab10 [5, 0, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block0398.g15958 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15959 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 3 Block0398.g15959 ⟨a15958, a15957, a15955, a15954, trivial, trivial, trivial⟩

theorem a15960 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0399.g15960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15961 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15961 ⟨trivial, a15960, trivial⟩

theorem a15962 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0399.g15962 ⟨trivial, a15961, trivial, trivial, trivial, trivial, trivial⟩

theorem a15963 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15963 ⟨trivial, a15962, trivial⟩

theorem a15964 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0399.g15964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15965 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0399.g15965 ⟨a15964, a15963, trivial, trivial, trivial, trivial, a15959, trivial⟩

theorem a15966 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block0399.g15966 ⟨a15965, a15953, a15923, a15921, trivial⟩

theorem a15967 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0399.g15967 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15968 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0399.g15968 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15969 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15969 ⟨trivial, a15968, trivial⟩

theorem a15970 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0399.g15970 ⟨trivial, a15969, trivial, a15967, trivial⟩

theorem a15971 : GoodAt (mkPar 10 4) tab10 [1, 4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15971 ⟨trivial, a15970, trivial⟩

theorem a15972 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0399.g15972 ⟨a15971, a15966, trivial⟩

theorem a15973 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0399.g15973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15974 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0399.g15974 ⟨trivial, trivial, a15973, trivial⟩

theorem a15975 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0399.g15975 ⟨trivial, trivial, a15974, trivial⟩

theorem a15976 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15976 ⟨trivial, a15975, trivial⟩

theorem a15977 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0399.g15977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15978 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0399.g15978 ⟨a15977, a15976, trivial, trivial, trivial, trivial⟩

theorem a15979 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0399.g15979 ⟨trivial, trivial, trivial, trivial⟩

theorem a15980 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15980 ⟨trivial, a15979, trivial⟩

theorem a15981 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0399.g15981 ⟨trivial, a15980, trivial, trivial⟩

theorem a15982 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0399.g15982 ⟨trivial, trivial, trivial, trivial⟩

theorem a15983 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0399.g15983 ⟨trivial, trivial, a15982, trivial⟩

theorem a15984 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15984 ⟨trivial, a15983, trivial⟩

theorem a15985 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 19 Block0399.g15985 ⟨trivial, a15984, a15981, trivial, trivial, trivial⟩

theorem a15986 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15986 ⟨trivial, a15985, trivial⟩

theorem a15987 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0399.g15987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15988 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0399.g15988 ⟨a15987, a15986, trivial, trivial, trivial, a15978, trivial⟩

theorem a15989 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0399.g15989 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15990 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0399.g15990 ⟨trivial, trivial, trivial, trivial⟩

theorem a15991 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0399.g15991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15992 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0399.g15992 ⟨trivial, trivial, trivial, trivial⟩

theorem a15993 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0399.g15993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15994 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0399.g15994 ⟨a15993, a15992, trivial, a15991, trivial⟩

theorem a15995 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0399.g15995 ⟨trivial, a15994, trivial⟩

theorem a15996 : GoodAt (mkPar 10 4) tab10 [5, 0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0399.g15996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15997 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 3 Block0399.g15997 ⟨a15996, a15995, a15990, a15989, trivial, trivial, trivial⟩

theorem a15998 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0399.g15998 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15999 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0399.g15999 ⟨trivial, trivial, a15998, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
