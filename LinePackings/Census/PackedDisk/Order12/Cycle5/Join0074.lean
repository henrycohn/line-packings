module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0296
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0297
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0298
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0299
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0073

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a11840 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0296.g11840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11841 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0296.g11841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11842 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0296.g11842 ⟨a11841, trivial, trivial, trivial, trivial, trivial, a11840, trivial⟩

theorem a11843 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0296.g11843 ⟨a11842, a11839, trivial, trivial, a11838, trivial⟩

theorem a11844 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0296.g11844 ⟨a11843, a11833, trivial⟩

theorem a11845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0296.g11845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11846 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0296.g11846 ⟨a11845, trivial, trivial⟩

theorem a11847 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11847 ⟨trivial, a11846, trivial⟩

theorem a11848 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11848 ⟨trivial, a11847, trivial⟩

theorem a11849 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0296.g11849 ⟨trivial, trivial, trivial⟩

theorem a11850 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11850 ⟨trivial, a11849, trivial⟩

theorem a11851 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0296.g11851 ⟨trivial, trivial, trivial, trivial⟩

theorem a11852 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11852 ⟨trivial, a11851, trivial⟩

theorem a11853 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0296.g11853 ⟨trivial, a11852, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11854 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0296.g11854 ⟨a11853, a11850, trivial, trivial, a11848, trivial⟩

theorem a11855 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0296.g11855 ⟨a11854, trivial, trivial⟩

theorem a11856 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0296.g11856 ⟨trivial, trivial, trivial, trivial⟩

theorem a11857 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0296.g11857 ⟨trivial, trivial, trivial, trivial, trivial, a11856, trivial⟩

theorem a11858 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0296.g11858 ⟨a11857, trivial, a11855, trivial⟩

theorem a11859 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0296.g11859 ⟨trivial, trivial, trivial, trivial⟩

theorem a11860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0296.g11860 ⟨a11859, trivial⟩

theorem a11861 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0296.g11861 ⟨a11860, trivial⟩

theorem a11862 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0296.g11862 ⟨a11861, trivial, trivial⟩

theorem a11863 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0296.g11863 ⟨trivial, trivial, trivial, trivial⟩

theorem a11864 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11864 ⟨trivial, a11863, trivial⟩

theorem a11865 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0296.g11865 ⟨a11864, trivial⟩

theorem a11866 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0296.g11866 ⟨trivial, a11865, trivial, trivial⟩

theorem a11867 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0296.g11867 ⟨a11866, a11862, trivial⟩

theorem a11868 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0296.g11868 ⟨trivial, trivial, trivial, trivial⟩

theorem a11869 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11869 ⟨trivial, a11868, trivial⟩

theorem a11870 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0296.g11870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11871 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0296.g11871 ⟨a11870, a11869, trivial⟩

theorem a11872 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0296.g11872 ⟨trivial, trivial, trivial⟩

theorem a11873 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0296.g11873 ⟨trivial, trivial, trivial, trivial⟩

theorem a11874 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11874 ⟨trivial, a11873, trivial⟩

theorem a11875 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11875 ⟨trivial, a11874, trivial⟩

theorem a11876 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0296.g11876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11877 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0296.g11877 ⟨a11876, a11875, a11872, trivial⟩

theorem a11878 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0296.g11878 ⟨trivial, a11877, trivial⟩

theorem a11879 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0296.g11879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11880 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11880 ⟨trivial, a11879, trivial⟩

theorem a11881 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0297.g11881 ⟨trivial, a11880, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11882 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0297.g11882 ⟨a11881, a11878, trivial, trivial, a11871, trivial⟩

theorem a11883 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0297.g11883 ⟨a11882, trivial, trivial⟩

theorem a11884 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0297.g11884 ⟨trivial, trivial, trivial⟩

theorem a11885 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11885 ⟨trivial, a11884, trivial⟩

theorem a11886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0297.g11886 ⟨trivial, a11885, trivial, trivial⟩

theorem a11887 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0297.g11887 ⟨trivial, trivial, trivial, trivial⟩

theorem a11888 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11888 ⟨trivial, a11887, trivial⟩

theorem a11889 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0297.g11889 ⟨trivial, a11888, trivial, trivial⟩

theorem a11890 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11890 ⟨trivial, a11889, trivial⟩

theorem a11891 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0297.g11891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11892 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0297.g11892 ⟨a11891, a11890, trivial, trivial, a11886, trivial⟩

theorem a11893 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0297.g11893 ⟨a11892, a11883, trivial⟩

theorem a11894 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11894 ⟨trivial, a11893, trivial⟩

theorem a11895 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0297.g11895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11896 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0297.g11896 ⟨a11895, trivial, trivial, trivial⟩

theorem a11897 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11897 ⟨trivial, a11896, trivial⟩

theorem a11898 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11898 ⟨trivial, a11897, trivial⟩

theorem a11899 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11899 ⟨trivial, a11898, trivial⟩

theorem a11900 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0297.g11900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11901 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0297.g11901 ⟨a11900, a11899, trivial, trivial⟩

theorem a11902 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0297.g11902 ⟨trivial, trivial, trivial, trivial⟩

theorem a11903 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11903 ⟨trivial, a11902, trivial⟩

theorem a11904 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0297.g11904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11905 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0297.g11905 ⟨a11904, a11903, trivial, a11901, trivial⟩

theorem a11906 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0297.g11906 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11907 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0297.g11907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11908 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0297.g11908 ⟨a11907, a11906, trivial⟩

theorem a11909 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0297.g11909 ⟨trivial, trivial, trivial, trivial⟩

theorem a11910 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0297.g11910 ⟨trivial, trivial, trivial, trivial, trivial, a11909, trivial⟩

theorem a11911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0297.g11911 ⟨a11910, a11908, trivial⟩

theorem a11912 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11912 ⟨trivial, a11911, trivial⟩

theorem a11913 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0297.g11913 ⟨trivial, trivial, trivial⟩

theorem a11914 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0297.g11914 ⟨trivial, trivial, trivial, trivial⟩

theorem a11915 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11915 ⟨trivial, a11914, trivial⟩

theorem a11916 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0297.g11916 ⟨trivial, a11915, trivial, trivial, trivial, a11913, trivial⟩

theorem a11917 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0297.g11917 ⟨a11916, a11912, trivial, trivial⟩

theorem a11918 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0297.g11918 ⟨trivial, trivial, trivial⟩

theorem a11919 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0297.g11919 ⟨trivial, a11918, trivial⟩

theorem a11920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0298.g11920 ⟨trivial, a11919, trivial, trivial⟩

theorem a11921 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0298.g11921 ⟨trivial, a11920, trivial⟩

theorem a11922 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0298.g11922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11923 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0298.g11923 ⟨a11922, a11921, a11917, trivial⟩

theorem a11924 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0298.g11924 ⟨trivial, a11923, trivial⟩

theorem a11925 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0298.g11925 ⟨trivial, trivial, trivial⟩

theorem a11926 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0298.g11926 ⟨trivial, a11925, trivial⟩

theorem a11927 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0298.g11927 ⟨trivial, a11926, trivial, trivial, trivial⟩

theorem a11928 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0298.g11928 ⟨trivial, trivial, trivial, trivial, a11927, trivial⟩

theorem a11929 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0298.g11929 ⟨trivial, trivial, trivial, trivial⟩

theorem a11930 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0298.g11930 ⟨trivial, trivial, trivial, trivial⟩

theorem a11931 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0298.g11931 ⟨trivial, a11930, a11929, trivial⟩

theorem a11932 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0298.g11932 ⟨trivial, a11931, trivial⟩

theorem a11933 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0298.g11933 ⟨trivial, a11932, trivial, trivial, trivial⟩

theorem a11934 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0298.g11934 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11935 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0298.g11935 ⟨trivial, a11934, trivial⟩

theorem a11936 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0298.g11936 ⟨trivial, a11935, trivial, a11933, trivial⟩

theorem a11937 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0298.g11937 ⟨a11936, trivial⟩

theorem a11938 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0298.g11938 ⟨trivial, a11937, trivial, trivial, trivial, trivial, a11928, trivial⟩

theorem a11939 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0298.g11939 ⟨a11938, a11924, trivial, trivial, trivial, trivial, a11905, trivial⟩

theorem a11940 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0298.g11940 ⟨a11939, a11894, a11867, trivial, trivial, a11858, trivial⟩

theorem a11941 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0298.g11941 ⟨a11940, trivial, trivial, a11844, trivial⟩

theorem a11942 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0298.g11942 ⟨a11941, trivial, trivial⟩

theorem a11943 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0298.g11943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11944 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0298.g11944 ⟨a11943, trivial, trivial⟩

theorem a11945 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0298.g11945 ⟨trivial, a11944, trivial⟩

theorem a11946 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0298.g11946 ⟨trivial, a11945, trivial⟩

theorem a11947 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0298.g11947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11948 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0298.g11948 ⟨a11947, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11949 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0298.g11949 ⟨a11948, trivial, trivial, a11946, trivial⟩

theorem a11950 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0298.g11950 ⟨a11949, trivial, trivial⟩

theorem a11951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0298.g11951 ⟨trivial, trivial, trivial, trivial⟩

theorem a11952 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0298.g11952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11953 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0298.g11953 ⟨a11952, trivial, trivial, trivial, a11951, trivial⟩

theorem a11954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0298.g11954 ⟨a11953, a11950, trivial⟩

theorem a11955 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0298.g11955 ⟨trivial, a11954, trivial⟩

theorem a11956 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0298.g11956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11957 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0298.g11957 ⟨a11956, trivial, trivial⟩

theorem a11958 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0298.g11958 ⟨trivial, trivial, a11957, trivial⟩

theorem a11959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0298.g11959 ⟨trivial, trivial, trivial⟩

theorem a11960 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0299.g11960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11961 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0299.g11961 ⟨a11960, trivial, trivial, trivial, a11959, trivial⟩

theorem a11962 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0299.g11962 ⟨a11961, trivial, trivial⟩

theorem a11963 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0299.g11963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11964 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0299.g11964 ⟨a11963, trivial, a11962, trivial⟩

theorem a11965 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11965 ⟨trivial, a11964, trivial⟩

theorem a11966 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0299.g11966 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11967 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0299.g11967 ⟨trivial, trivial, trivial, trivial⟩

theorem a11968 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11968 ⟨trivial, a11967, trivial⟩

theorem a11969 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0299.g11969 ⟨a11968, trivial⟩

theorem a11970 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0299.g11970 ⟨trivial, a11969, trivial, trivial⟩

theorem a11971 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11971 ⟨trivial, a11970, trivial⟩

theorem a11972 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11972 ⟨trivial, a11971, trivial⟩

theorem a11973 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0299.g11973 ⟨trivial, trivial, trivial⟩

theorem a11974 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0299.g11974 ⟨trivial, a11973, trivial, trivial⟩

theorem a11975 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0299.g11975 ⟨trivial, trivial, trivial, a11974, trivial⟩

theorem a11976 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11976 ⟨trivial, a11975, trivial⟩

theorem a11977 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0299.g11977 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11978 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11978 ⟨trivial, a11977, trivial⟩

theorem a11979 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 767 Block0299.g11979 ⟨trivial, a11978, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11980 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 110 Block0299.g11980 ⟨a11979, a11976, trivial, trivial, a11972, trivial, trivial, trivial, a11966, trivial⟩

theorem a11981 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0299.g11981 ⟨a11980, a11965, trivial, trivial, trivial, a11958, trivial⟩

theorem a11982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0299.g11982 ⟨a11981, a11955, trivial, trivial⟩

theorem a11983 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0299.g11983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11984 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0299.g11984 ⟨a11983, trivial, trivial⟩

theorem a11985 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0299.g11985 ⟨trivial, trivial, a11984, trivial⟩

theorem a11986 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0299.g11986 ⟨trivial, trivial, trivial⟩

theorem a11987 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0299.g11987 ⟨trivial, trivial, trivial, trivial⟩

theorem a11988 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11988 ⟨trivial, a11987, trivial⟩

theorem a11989 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0299.g11989 ⟨trivial, a11988, trivial, trivial, a11986, trivial⟩

theorem a11990 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0299.g11990 ⟨a11989, trivial, trivial⟩

theorem a11991 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0299.g11991 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11992 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0299.g11992 ⟨a11991, a11990, trivial⟩

theorem a11993 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11993 ⟨trivial, a11992, trivial⟩

theorem a11994 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0299.g11994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11995 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0299.g11995 ⟨trivial, trivial, trivial, trivial⟩

theorem a11996 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0299.g11996 ⟨trivial, trivial, a11995, trivial⟩

theorem a11997 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11997 ⟨trivial, a11996, trivial⟩

theorem a11998 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0299.g11998 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11999 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0299.g11999 ⟨trivial, a11998, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
