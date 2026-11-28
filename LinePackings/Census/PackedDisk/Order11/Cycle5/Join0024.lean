module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0096
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0097
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0098
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0099
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0023

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a3840 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0096.g3840 ⟨a3839, a3837, trivial⟩

theorem a3841 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0096.g3841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3842 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0096.g3842 ⟨a3841, trivial, trivial⟩

theorem a3843 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0096.g3843 ⟨a3842, trivial, trivial⟩

theorem a3844 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0096.g3844 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3845 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0096.g3845 ⟨a3844, a3843, trivial⟩

theorem a3846 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0096.g3846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3847 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0096.g3847 ⟨a3846, trivial, trivial, trivial, trivial⟩

theorem a3848 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0096.g3848 ⟨a3847, trivial, trivial⟩

theorem a3849 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0096.g3849 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3850 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0096.g3850 ⟨a3849, a3848, trivial⟩

theorem a3851 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0096.g3851 ⟨trivial, a3850, trivial⟩

theorem a3852 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0096.g3852 ⟨trivial, trivial, trivial, trivial⟩

theorem a3853 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0096.g3853 ⟨trivial, trivial, trivial, trivial⟩

theorem a3854 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0096.g3854 ⟨trivial, a3853, trivial⟩

theorem a3855 : GoodAt (mkPar 11 5) tab11 [6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0096.g3855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3856 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0096.g3856 ⟨a3855, a3854, trivial, trivial, trivial, trivial, a3852, trivial⟩

theorem a3857 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0096.g3857 ⟨a3856, a3851, a3845, trivial⟩

theorem a3858 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0096.g3858 ⟨trivial, trivial, trivial⟩

theorem a3859 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0096.g3859 ⟨trivial, a3858, trivial, trivial, trivial, trivial⟩

theorem a3860 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0096.g3860 ⟨a3859, trivial, trivial⟩

theorem a3861 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0096.g3861 ⟨trivial, trivial, a3860, trivial⟩

theorem a3862 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0096.g3862 ⟨trivial, trivial, trivial⟩

theorem a3863 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0096.g3863 ⟨trivial, a3862, trivial⟩

theorem a3864 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0096.g3864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3865 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0096.g3865 ⟨a3864, a3863, trivial, trivial⟩

theorem a3866 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0096.g3866 ⟨a3865, trivial, trivial⟩

theorem a3867 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0096.g3867 ⟨trivial, trivial, trivial⟩

theorem a3868 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0096.g3868 ⟨trivial, a3867, trivial, trivial⟩

theorem a3869 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0096.g3869 ⟨trivial, a3868, trivial⟩

theorem a3870 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0096.g3870 ⟨trivial, a3869, trivial, trivial, trivial, trivial⟩

theorem a3871 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0096.g3871 ⟨a3870, a3866, trivial⟩

theorem a3872 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0096.g3872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3873 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0096.g3873 ⟨a3872, trivial, trivial, trivial, trivial, trivial⟩

theorem a3874 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0096.g3874 ⟨a3873, trivial, trivial⟩

theorem a3875 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0096.g3875 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3876 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0096.g3876 ⟨a3875, a3874, trivial⟩

theorem a3877 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0096.g3877 ⟨trivial, a3876, trivial⟩

theorem a3878 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0096.g3878 ⟨trivial, trivial, trivial, trivial⟩

theorem a3879 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0096.g3879 ⟨trivial, trivial, trivial⟩

theorem a3880 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3880 ⟨trivial, a3879, trivial⟩

theorem a3881 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0097.g3881 ⟨trivial, a3880, trivial, trivial⟩

theorem a3882 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0097.g3882 ⟨trivial, trivial, trivial, trivial⟩

theorem a3883 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3883 ⟨trivial, a3882, trivial⟩

theorem a3884 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0097.g3884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3885 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0097.g3885 ⟨a3884, a3883, a3881, trivial⟩

theorem a3886 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3886 ⟨trivial, a3885, trivial⟩

theorem a3887 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0097.g3887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3888 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3888 ⟨trivial, a3887, trivial⟩

theorem a3889 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block0097.g3889 ⟨trivial, a3888, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3890 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0097.g3890 ⟨a3889, a3886, trivial, trivial, trivial, a3878, trivial⟩

theorem a3891 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0097.g3891 ⟨a3890, a3877, a3871, trivial⟩

theorem a3892 : GoodAt (mkPar 11 5) tab11 [0, 1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0097.g3892 ⟨trivial, trivial, trivial, trivial⟩

theorem a3893 : GoodAt (mkPar 11 5) tab11 [1, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3893 ⟨trivial, a3892, trivial⟩

theorem a3894 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0097.g3894 ⟨a3893, a3891, trivial⟩

theorem a3895 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0097.g3895 ⟨trivial, trivial, trivial, trivial⟩

theorem a3896 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0097.g3896 ⟨trivial, trivial, trivial, trivial⟩

theorem a3897 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3897 ⟨trivial, a3896, trivial⟩

theorem a3898 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0097.g3898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3899 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0097.g3899 ⟨a3898, a3897, trivial, a3895, trivial⟩

theorem a3900 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0097.g3900 ⟨trivial, trivial, trivial, trivial⟩

theorem a3901 : GoodAt (mkPar 11 5) tab11 [5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0097.g3901 ⟨trivial, trivial, a3900, trivial⟩

theorem a3902 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0097.g3902 ⟨trivial, trivial, trivial, trivial⟩

theorem a3903 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0097.g3903 ⟨trivial, trivial, trivial, trivial⟩

theorem a3904 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3904 ⟨trivial, a3903, trivial⟩

theorem a3905 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0097.g3905 ⟨trivial, trivial, trivial⟩

theorem a3906 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block0097.g3906 ⟨trivial, a3905, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3907 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0097.g3907 ⟨a3906, a3904, trivial, a3902, trivial⟩

theorem a3908 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3908 ⟨trivial, a3907, trivial⟩

theorem a3909 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0097.g3909 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3910 : GoodAt (mkPar 11 5) tab11 [3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3910 ⟨trivial, a3909, trivial⟩

theorem a3911 : GoodAt (mkPar 11 5) tab11 [0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0097.g3911 ⟨trivial, a3910, trivial, trivial, trivial, trivial⟩

theorem a3912 : GoodAt (mkPar 11 5) tab11 [7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0097.g3912 ⟨trivial, a3911, trivial⟩

theorem a3913 : GoodAt (mkPar 11 5) tab11 [7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block0097.g3913 ⟨trivial, a3912, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3914 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block0097.g3914 ⟨a3913, a3908, a3901, trivial, trivial, trivial, trivial, a3899, trivial⟩

theorem a3915 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0097.g3915 ⟨a3914, a3894, a3861, trivial, trivial, a3857, trivial⟩

theorem a3916 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0097.g3916 ⟨a3915, a3840, a3788, trivial⟩

theorem a3917 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0097.g3917 ⟨trivial, trivial, trivial⟩

theorem a3918 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0097.g3918 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3919 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0097.g3919 ⟨a3918, trivial, trivial⟩

theorem a3920 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3920 ⟨trivial, a3919, trivial⟩

theorem a3921 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0098.g3921 ⟨trivial, trivial, trivial, trivial⟩

theorem a3922 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3922 ⟨trivial, a3921, trivial⟩

theorem a3923 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0098.g3923 ⟨trivial, a3922, trivial, trivial, trivial, trivial, trivial⟩

theorem a3924 : GoodAt (mkPar 11 5) tab11 [0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0098.g3924 ⟨a3923, a3920, a3917, trivial⟩

theorem a3925 : GoodAt (mkPar 11 5) tab11 [1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3925 ⟨trivial, a3924, trivial⟩

theorem a3926 : GoodAt (mkPar 11 5) tab11 [5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0098.g3926 ⟨a3925, a3916, trivial⟩

theorem a3927 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0098.g3927 ⟨trivial, trivial, trivial, trivial⟩

theorem a3928 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3928 ⟨trivial, a3927, trivial⟩

theorem a3929 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0098.g3929 ⟨a3928, trivial⟩

theorem a3930 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0098.g3930 ⟨trivial, a3929, trivial, trivial⟩

theorem a3931 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0098.g3931 ⟨a3930, trivial⟩

theorem a3932 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0098.g3932 ⟨a3931, trivial⟩

theorem a3933 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0098.g3933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3934 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0098.g3934 ⟨a3933, trivial, trivial⟩

theorem a3935 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3935 ⟨trivial, a3934, trivial⟩

theorem a3936 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0098.g3936 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3937 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0098.g3937 ⟨a3936, a3935, trivial⟩

theorem a3938 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3938 ⟨trivial, a3937, trivial⟩

theorem a3939 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0098.g3939 ⟨trivial, trivial, trivial, trivial⟩

theorem a3940 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3940 ⟨trivial, a3939, trivial⟩

theorem a3941 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0098.g3941 ⟨trivial, a3940, trivial, trivial, trivial, trivial, trivial⟩

theorem a3942 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0098.g3942 ⟨a3941, a3938, trivial, trivial, trivial⟩

theorem a3943 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0098.g3943 ⟨a3942, a3932, trivial⟩

theorem a3944 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0098.g3944 ⟨trivial, trivial, trivial⟩

theorem a3945 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0098.g3945 ⟨a3944, trivial⟩

theorem a3946 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3946 ⟨trivial, a3945, trivial⟩

theorem a3947 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3947 ⟨trivial, a3946, trivial⟩

theorem a3948 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0098.g3948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3949 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0098.g3949 ⟨a3948, a3947, trivial⟩

theorem a3950 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0098.g3950 ⟨trivial, trivial, a3949, trivial⟩

theorem a3951 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0098.g3951 ⟨trivial, trivial, trivial, trivial⟩

theorem a3952 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0098.g3952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3953 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0098.g3953 ⟨a3952, trivial, trivial, trivial, trivial⟩

theorem a3954 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0098.g3954 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3955 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0098.g3955 ⟨a3954, a3953, trivial⟩

theorem a3956 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0098.g3956 ⟨a3955, trivial⟩

theorem a3957 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0098.g3957 ⟨trivial, a3956, trivial⟩

theorem a3958 : GoodAt (mkPar 11 5) tab11 [0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0098.g3958 ⟨trivial, trivial, trivial⟩

theorem a3959 : GoodAt (mkPar 11 5) tab11 [2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0098.g3959 ⟨a3958, trivial⟩

theorem a3960 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0099.g3960 ⟨trivial, a3959, trivial, trivial, trivial⟩

theorem a3961 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0099.g3961 ⟨a3960, a3957, a3951, trivial⟩

theorem a3962 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0099.g3962 ⟨a3961, trivial⟩

theorem a3963 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0099.g3963 ⟨trivial, trivial, trivial, trivial⟩

theorem a3964 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0099.g3964 ⟨trivial, a3963, trivial, trivial, trivial, trivial⟩

theorem a3965 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0099.g3965 ⟨a3964, trivial, trivial⟩

theorem a3966 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0099.g3966 ⟨a3965, a3962, trivial⟩

theorem a3967 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0099.g3967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3968 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0099.g3968 ⟨a3967, trivial, trivial, trivial, trivial⟩

theorem a3969 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0099.g3969 ⟨a3968, a3966, trivial⟩

theorem a3970 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0099.g3970 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3971 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0099.g3971 ⟨a3970, trivial, trivial⟩

theorem a3972 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3972 ⟨trivial, a3971, trivial⟩

theorem a3973 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0099.g3973 ⟨trivial, trivial, a3972, trivial⟩

theorem a3974 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0099.g3974 ⟨trivial, trivial, trivial, trivial⟩

theorem a3975 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0099.g3975 ⟨trivial, trivial, trivial⟩

theorem a3976 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3976 ⟨trivial, a3975, trivial⟩

theorem a3977 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3977 ⟨trivial, a3976, trivial⟩

theorem a3978 : GoodAt (mkPar 11 5) tab11 [0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0099.g3978 ⟨trivial, trivial, trivial, trivial⟩

theorem a3979 : GoodAt (mkPar 11 5) tab11 [1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3979 ⟨trivial, a3978, trivial⟩

theorem a3980 : GoodAt (mkPar 11 5) tab11 [5, 5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0099.g3980 ⟨trivial, a3979, trivial, trivial⟩

theorem a3981 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block0099.g3981 ⟨trivial, trivial, a3980, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3982 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0099.g3982 ⟨a3981, a3977, a3974, trivial, trivial, a3973, trivial⟩

theorem a3983 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0099.g3983 ⟨a3982, a3969, trivial⟩

theorem a3984 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3984 ⟨trivial, a3983, trivial⟩

theorem a3985 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0099.g3985 ⟨trivial, trivial, trivial, trivial⟩

theorem a3986 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0099.g3986 ⟨a3985, trivial⟩

theorem a3987 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3987 ⟨trivial, a3986, trivial⟩

theorem a3988 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3988 ⟨trivial, a3987, trivial⟩

theorem a3989 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0099.g3989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3990 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0099.g3990 ⟨a3989, a3988, trivial⟩

theorem a3991 : GoodAt (mkPar 11 5) tab11 [4, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0099.g3991 ⟨trivial, trivial, trivial, trivial⟩

theorem a3992 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0099.g3992 ⟨trivial, trivial, trivial⟩

theorem a3993 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3993 ⟨trivial, a3992, trivial⟩

theorem a3994 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0099.g3994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3995 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0099.g3995 ⟨a3994, trivial, trivial⟩

theorem a3996 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3996 ⟨trivial, a3995, trivial⟩

theorem a3997 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3997 ⟨trivial, a3996, trivial⟩

theorem a3998 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0099.g3998 ⟨trivial, a3997, trivial⟩

theorem a3999 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0099.g3999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
