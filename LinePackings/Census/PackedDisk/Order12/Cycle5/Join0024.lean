module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0096
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0097
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0098
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0099
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0023

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a3840 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0096.g3840 ⟨trivial, a3839, trivial⟩

theorem a3841 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0096.g3841 ⟨trivial, a3840, trivial⟩

theorem a3842 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0096.g3842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3843 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0096.g3843 ⟨a3842, a3841, a3835, trivial, trivial, trivial, a3834, trivial⟩

theorem a3844 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0096.g3844 ⟨a3843, trivial, trivial⟩

theorem a3845 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0096.g3845 ⟨trivial, trivial, trivial, trivial⟩

theorem a3846 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0096.g3846 ⟨trivial, trivial, a3845, trivial⟩

theorem a3847 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0096.g3847 ⟨trivial, a3846, trivial⟩

theorem a3848 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0096.g3848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3849 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0096.g3849 ⟨a3848, a3847, trivial, trivial, trivial⟩

theorem a3850 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0096.g3850 ⟨a3849, trivial⟩

theorem a3851 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0096.g3851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3852 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0096.g3852 ⟨a3851, trivial, trivial, trivial⟩

theorem a3853 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0096.g3853 ⟨trivial, a3852, trivial⟩

theorem a3854 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0096.g3854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3855 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0096.g3855 ⟨a3854, a3853, trivial, trivial, trivial⟩

theorem a3856 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0096.g3856 ⟨a3855, trivial⟩

theorem a3857 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0096.g3857 ⟨trivial, a3856, a3850, trivial⟩

theorem a3858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0096.g3858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3859 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0096.g3859 ⟨a3858, trivial, trivial⟩

theorem a3860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0096.g3860 ⟨trivial, a3859, trivial⟩

theorem a3861 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0096.g3861 ⟨trivial, a3860, trivial⟩

theorem a3862 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0096.g3862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3863 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0096.g3863 ⟨a3862, a3861, trivial, trivial⟩

theorem a3864 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0096.g3864 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3865 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0096.g3865 ⟨a3864, trivial⟩

theorem a3866 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0096.g3866 ⟨a3865, trivial, a3863, trivial⟩

theorem a3867 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0096.g3867 ⟨trivial, trivial, trivial, trivial⟩

theorem a3868 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0096.g3868 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3869 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0096.g3869 ⟨trivial, trivial, trivial, trivial, trivial, a3868, trivial⟩

theorem a3870 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0096.g3870 ⟨trivial, trivial, a3869, trivial⟩

theorem a3871 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0096.g3871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3870, trivial⟩

theorem a3872 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0096.g3872 ⟨a3871, a3867, trivial, trivial⟩

theorem a3873 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0096.g3873 ⟨trivial, trivial, trivial, trivial⟩

theorem a3874 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0096.g3874 ⟨trivial, a3873, trivial⟩

theorem a3875 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0096.g3875 ⟨trivial, a3874, trivial, trivial, trivial⟩

theorem a3876 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0096.g3876 ⟨trivial, trivial, trivial, trivial, trivial, a3875, trivial⟩

theorem a3877 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0096.g3877 ⟨a3876, a3872, trivial⟩

theorem a3878 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0096.g3878 ⟨trivial, a3877, trivial⟩

theorem a3879 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0096.g3879 ⟨trivial, trivial, trivial, trivial⟩

theorem a3880 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0097.g3880 ⟨trivial, trivial, a3879, trivial⟩

theorem a3881 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0097.g3881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3882 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0097.g3882 ⟨trivial, trivial, trivial, trivial⟩

theorem a3883 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0097.g3883 ⟨trivial, trivial, trivial, trivial⟩

theorem a3884 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3884 ⟨trivial, a3883, trivial⟩

theorem a3885 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0097.g3885 ⟨trivial, a3884, trivial, trivial, trivial⟩

theorem a3886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0097.g3886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3887 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3887 ⟨trivial, a3886, trivial⟩

theorem a3888 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0097.g3888 ⟨trivial, a3887, a3885, trivial⟩

theorem a3889 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3889 ⟨trivial, a3888, trivial⟩

theorem a3890 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0097.g3890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3891 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0097.g3891 ⟨a3890, a3889, a3882, a3881, trivial, trivial, trivial, a3880, trivial⟩

theorem a3892 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0097.g3892 ⟨a3891, a3878, trivial, trivial⟩

theorem a3893 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3893 ⟨trivial, a3892, trivial⟩

theorem a3894 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0097.g3894 ⟨trivial, trivial, trivial, trivial⟩

theorem a3895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3895 ⟨trivial, a3894, trivial⟩

theorem a3896 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3896 ⟨trivial, a3895, trivial⟩

theorem a3897 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0097.g3897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3898 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0097.g3898 ⟨a3897, a3896, trivial, trivial⟩

theorem a3899 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0097.g3899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3900 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0097.g3900 ⟨trivial, trivial, a3899, trivial⟩

theorem a3901 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3901 ⟨trivial, a3900, trivial⟩

theorem a3902 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0097.g3902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3903 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0097.g3903 ⟨a3902, a3901, trivial, trivial, trivial⟩

theorem a3904 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0097.g3904 ⟨a3903, trivial⟩

theorem a3905 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0097.g3905 ⟨trivial, a3904, trivial, trivial, trivial, a3898, trivial⟩

theorem a3906 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0097.g3906 ⟨a3905, a3893, a3866, a3857, trivial, a3844, trivial⟩

theorem a3907 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0097.g3907 ⟨a3906, a3832, a3721, trivial, trivial⟩

theorem a3908 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0097.g3908 ⟨a3907, trivial, trivial⟩

theorem a3909 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0097.g3909 ⟨trivial, trivial, trivial, trivial⟩

theorem a3910 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0097.g3910 ⟨trivial, trivial, a3909, trivial⟩

theorem a3911 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0097.g3911 ⟨trivial, trivial, trivial⟩

theorem a3912 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0097.g3912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3913 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 46 Block0097.g3913 ⟨a3912, trivial, a3911, trivial, trivial, trivial, a3910, trivial⟩

theorem a3914 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0097.g3914 ⟨a3913, trivial, trivial, trivial⟩

theorem a3915 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0097.g3915 ⟨trivial, trivial, trivial, trivial⟩

theorem a3916 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3916 ⟨trivial, a3915, trivial⟩

theorem a3917 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0097.g3917 ⟨trivial, a3916, trivial⟩

theorem a3918 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0097.g3918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3919 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0097.g3919 ⟨a3918, a3917, trivial, trivial⟩

theorem a3920 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3920 ⟨trivial, a3919, trivial⟩

theorem a3921 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0098.g3921 ⟨trivial, a3920, trivial, trivial⟩

theorem a3922 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0098.g3922 ⟨trivial, trivial, a3921, trivial⟩

theorem a3923 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0098.g3923 ⟨trivial, trivial, trivial⟩

theorem a3924 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3924 ⟨trivial, a3923, trivial⟩

theorem a3925 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0098.g3925 ⟨trivial, a3924, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3926 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0098.g3926 ⟨a3925, trivial, trivial⟩

theorem a3927 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3927 ⟨trivial, a3926, trivial⟩

theorem a3928 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0098.g3928 ⟨trivial, a3927, trivial, trivial⟩

theorem a3929 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0098.g3929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3930 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0098.g3930 ⟨a3929, trivial, trivial, trivial⟩

theorem a3931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0098.g3931 ⟨trivial, trivial, a3930, trivial⟩

theorem a3932 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0098.g3932 ⟨trivial, trivial, trivial, trivial⟩

theorem a3933 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0098.g3933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3934 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0098.g3934 ⟨trivial, trivial, a3933, trivial⟩

theorem a3935 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3935 ⟨trivial, a3934, trivial⟩

theorem a3936 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0098.g3936 ⟨trivial, a3935, trivial, trivial, trivial⟩

theorem a3937 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3937 ⟨trivial, a3936, trivial⟩

theorem a3938 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3938 ⟨trivial, a3937, trivial⟩

theorem a3939 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0098.g3939 ⟨trivial, trivial, trivial⟩

theorem a3940 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0098.g3940 ⟨a3939, trivial⟩

theorem a3941 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 255 Block0098.g3941 ⟨a3940, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3942 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0098.g3942 ⟨a3941, a3938, a3932, trivial, trivial, trivial, a3931, trivial⟩

theorem a3943 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0098.g3943 ⟨a3942, trivial, trivial⟩

theorem a3944 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3944 ⟨trivial, a3943, trivial⟩

theorem a3945 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0098.g3945 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3946 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0098.g3946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3947 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3947 ⟨trivial, a3946, trivial⟩

theorem a3948 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0098.g3948 ⟨trivial, a3947, trivial, trivial⟩

theorem a3949 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0098.g3949 ⟨trivial, trivial, a3948, trivial⟩

theorem a3950 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0098.g3950 ⟨trivial, trivial, trivial, trivial⟩

theorem a3951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3951 ⟨trivial, a3950, trivial⟩

theorem a3952 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3952 ⟨trivial, a3951, trivial⟩

theorem a3953 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0098.g3953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3954 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0098.g3954 ⟨a3953, a3952, trivial, trivial⟩

theorem a3955 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0098.g3955 ⟨trivial, a3954, trivial⟩

theorem a3956 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 734 Block0098.g3956 ⟨trivial, a3955, trivial, trivial, a3949, trivial, trivial, trivial, trivial, a3945, trivial⟩

theorem a3957 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0098.g3957 ⟨a3956, a3944, a3928, a3922, trivial, trivial, a3914, trivial⟩

theorem a3958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0098.g3958 ⟨a3957, trivial, trivial⟩

theorem a3959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0098.g3959 ⟨trivial, trivial, trivial, trivial⟩

theorem a3960 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3960 ⟨trivial, a3959, trivial⟩

theorem a3961 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3961 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3962 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0099.g3962 ⟨trivial, trivial, trivial, a3961, trivial⟩

theorem a3963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3963 ⟨trivial, a3962, trivial⟩

theorem a3964 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3965 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3965 ⟨trivial, a3964, trivial⟩

theorem a3966 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3966 ⟨trivial, a3965, trivial⟩

theorem a3967 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0099.g3967 ⟨trivial, a3966, trivial, trivial, trivial, a3963, trivial⟩

theorem a3968 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0099.g3968 ⟨a3967, a3960, trivial, trivial⟩

theorem a3969 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3970 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3970 ⟨trivial, a3969, trivial⟩

theorem a3971 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3971 ⟨trivial, a3970, trivial⟩

theorem a3972 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0099.g3972 ⟨trivial, a3971, trivial, trivial, trivial⟩

theorem a3973 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3973 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3974 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3974 ⟨trivial, a3973, trivial⟩

theorem a3975 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0099.g3975 ⟨trivial, a3974, trivial, trivial, trivial, trivial, a3972, trivial⟩

theorem a3976 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0099.g3976 ⟨a3975, trivial, a3968, trivial⟩

theorem a3977 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3978 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0099.g3978 ⟨a3977, trivial, trivial⟩

theorem a3979 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3979 ⟨trivial, a3978, trivial⟩

theorem a3980 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3980 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3981 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0099.g3981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3982 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0099.g3982 ⟨a3981, a3980, trivial⟩

theorem a3983 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3983 ⟨trivial, a3982, trivial⟩

theorem a3984 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3984 ⟨trivial, a3983, trivial⟩

theorem a3985 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3986 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0099.g3986 ⟨a3985, a3984, trivial⟩

theorem a3987 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0099.g3987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3988 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0099.g3988 ⟨a3987, trivial, trivial, trivial⟩

theorem a3989 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3989 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3990 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0099.g3990 ⟨trivial, trivial, trivial, trivial, trivial, a3989, trivial⟩

theorem a3991 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0099.g3991 ⟨a3990, a3988, trivial⟩

theorem a3992 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3992 ⟨trivial, a3991, trivial⟩

theorem a3993 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0099.g3993 ⟨trivial, trivial, trivial, trivial⟩

theorem a3994 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3995 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3995 ⟨trivial, a3994, trivial⟩

theorem a3996 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0099.g3996 ⟨trivial, a3995, trivial⟩

theorem a3997 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0099.g3997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3998 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0099.g3998 ⟨a3997, a3996, a3993, trivial, trivial⟩

theorem a3999 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0099.g3999 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
