module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1672
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1673
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1674
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1675
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0417

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a66880 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1672.g66880 ⟨trivial, a66879, trivial⟩

theorem a66881 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1672.g66881 ⟨trivial, a66880, trivial, trivial, trivial⟩

theorem a66882 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1672.g66882 ⟨trivial, a66881, trivial⟩

theorem a66883 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1672.g66883 ⟨trivial, a66882, trivial, trivial, a66878, trivial⟩

theorem a66884 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1672.g66884 ⟨a66883, a66875, trivial⟩

theorem a66885 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1672.g66885 ⟨a66884, trivial⟩

theorem a66886 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1672.g66886 ⟨a66885, a66852, trivial, trivial⟩

theorem a66887 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1672.g66887 ⟨a66886, a66781, trivial⟩

theorem a66888 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1672.g66888 ⟨a66887, trivial⟩

theorem a66889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1672.g66889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66890 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1672.g66890 ⟨a66889, trivial, trivial⟩

theorem a66891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1672.g66891 ⟨trivial, trivial, a66890, trivial⟩

theorem a66892 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1672.g66892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66893 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1672.g66893 ⟨a66892, trivial, trivial, trivial, trivial⟩

theorem a66894 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1672.g66894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1672.g66895 ⟨a66894, a66893, trivial⟩

theorem a66896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1672.g66896 ⟨trivial, a66895, trivial⟩

theorem a66897 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1672.g66897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66898 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1672.g66898 ⟨a66897, a66896, trivial, trivial⟩

theorem a66899 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1672.g66899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66900 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1672.g66900 ⟨a66899, a66898, trivial⟩

theorem a66901 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1672.g66901 ⟨trivial, a66900, trivial⟩

theorem a66902 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1672.g66902 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66903 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1672.g66903 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66904 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1672.g66904 ⟨trivial, trivial, a66903, trivial⟩

theorem a66905 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1672.g66905 ⟨trivial, a66904, trivial⟩

theorem a66906 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block1672.g66906 ⟨trivial, a66905, trivial, trivial, trivial, trivial, trivial, trivial, a66902, trivial⟩

theorem a66907 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1672.g66907 ⟨a66906, a66901, trivial, trivial, trivial, a66891, trivial⟩

theorem a66908 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1672.g66908 ⟨a66907, trivial, trivial⟩

theorem a66909 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1672.g66909 ⟨trivial, trivial, trivial, trivial⟩

theorem a66910 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1672.g66910 ⟨a66909, trivial, trivial⟩

theorem a66911 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1672.g66911 ⟨trivial, trivial, trivial⟩

theorem a66912 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1672.g66912 ⟨trivial, a66911, trivial⟩

theorem a66913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1672.g66913 ⟨trivial, a66912, trivial, trivial⟩

theorem a66914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1672.g66914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66915 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1672.g66915 ⟨trivial, trivial, a66914, trivial⟩

theorem a66916 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1672.g66916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66917 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1672.g66917 ⟨trivial, trivial, trivial, trivial, a66916, trivial⟩

theorem a66918 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1672.g66918 ⟨a66917, a66915, trivial⟩

theorem a66919 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1672.g66919 ⟨trivial, trivial, trivial, trivial⟩

theorem a66920 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1673.g66920 ⟨trivial, trivial, trivial⟩

theorem a66921 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1673.g66921 ⟨trivial, a66920, trivial⟩

theorem a66922 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1673.g66922 ⟨trivial, trivial, trivial, trivial⟩

theorem a66923 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1673.g66923 ⟨trivial, trivial, trivial, trivial, trivial, a66922, trivial⟩

theorem a66924 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1673.g66924 ⟨a66923, a66921, a66919, trivial, trivial, a66918, trivial⟩

theorem a66925 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1673.g66925 ⟨a66924, a66913, trivial, trivial⟩

theorem a66926 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1673.g66926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66927 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1673.g66927 ⟨trivial, trivial, trivial⟩

theorem a66928 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1673.g66928 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66929 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1673.g66929 ⟨a66928, a66927, trivial⟩

theorem a66930 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1673.g66930 ⟨trivial, a66929, trivial⟩

theorem a66931 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1673.g66931 ⟨trivial, trivial, trivial, trivial⟩

theorem a66932 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1673.g66932 ⟨trivial, trivial, trivial, trivial⟩

theorem a66933 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1673.g66933 ⟨trivial, a66932, trivial⟩

theorem a66934 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1673.g66934 ⟨trivial, a66933, trivial, trivial, trivial, trivial, trivial, a66931, trivial⟩

theorem a66935 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1673.g66935 ⟨a66934, a66930, a66926, trivial, trivial⟩

theorem a66936 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1673.g66936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66937 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1673.g66937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66938 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1673.g66938 ⟨trivial, a66937, trivial⟩

theorem a66939 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1673.g66939 ⟨trivial, a66938, a66936, trivial⟩

theorem a66940 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1673.g66940 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66941 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1673.g66941 ⟨trivial, trivial, trivial, trivial⟩

theorem a66942 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block1673.g66942 ⟨trivial, trivial, a66941, trivial, trivial, trivial, a66940, trivial⟩

theorem a66943 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block1673.g66943 ⟨a66942, trivial, a66939, trivial, trivial, a66935, trivial⟩

theorem a66944 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1673.g66944 ⟨a66943, trivial, a66925, trivial⟩

theorem a66945 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1673.g66945 ⟨trivial, trivial, trivial, trivial⟩

theorem a66946 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1673.g66946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66947 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1673.g66947 ⟨a66946, trivial, a66945, trivial⟩

theorem a66948 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1673.g66948 ⟨trivial, a66947, trivial⟩

theorem a66949 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1673.g66949 ⟨a66948, a66944, trivial⟩

theorem a66950 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1673.g66950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66951 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1673.g66951 ⟨trivial, trivial, trivial⟩

theorem a66952 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1673.g66952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a66951, trivial⟩

theorem a66953 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1673.g66953 ⟨a66952, a66950, trivial, trivial⟩

theorem a66954 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1673.g66954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66955 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1673.g66955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a66954, trivial⟩

theorem a66956 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1673.g66956 ⟨a66955, trivial, trivial, a66953, trivial⟩

theorem a66957 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1673.g66957 ⟨trivial, trivial, trivial⟩

theorem a66958 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1673.g66958 ⟨trivial, a66957, trivial⟩

theorem a66959 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1673.g66959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66960 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1674.g66960 ⟨a66959, a66958, trivial, trivial, trivial⟩

theorem a66961 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1674.g66961 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66962 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1674.g66962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a66961, trivial⟩

theorem a66963 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1674.g66963 ⟨a66962, trivial, trivial, a66960, trivial⟩

theorem a66964 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66964 ⟨trivial, a66963, trivial⟩

theorem a66965 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1674.g66965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66966 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1674.g66966 ⟨trivial, trivial, trivial, trivial, a66965, trivial⟩

theorem a66967 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1674.g66967 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66968 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1674.g66968 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66969 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66969 ⟨trivial, a66968, trivial⟩

theorem a66970 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1674.g66970 ⟨trivial, a66969, trivial, trivial, a66967, trivial⟩

theorem a66971 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66971 ⟨trivial, a66970, trivial⟩

theorem a66972 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1674.g66972 ⟨trivial, a66971, trivial, trivial, trivial, trivial, trivial, a66966, trivial⟩

theorem a66973 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1674.g66973 ⟨a66972, a66964, trivial, trivial, trivial, trivial, a66956, trivial⟩

theorem a66974 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1674.g66974 ⟨a66973, a66949, a66910, trivial, trivial⟩

theorem a66975 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1674.g66975 ⟨a66974, trivial⟩

theorem a66976 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1674.g66976 ⟨trivial, trivial, trivial, trivial⟩

theorem a66977 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1674.g66977 ⟨trivial, trivial, a66976, trivial⟩

theorem a66978 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66978 ⟨trivial, a66977, trivial⟩

theorem a66979 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1674.g66979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66980 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1674.g66980 ⟨a66979, a66978, trivial, trivial, trivial⟩

theorem a66981 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1674.g66981 ⟨a66980, trivial⟩

theorem a66982 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1674.g66982 ⟨a66981, a66975, trivial⟩

theorem a66983 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1674.g66983 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66984 ⟨trivial, a66983, trivial⟩

theorem a66985 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1674.g66985 ⟨trivial, trivial, trivial⟩

theorem a66986 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1674.g66986 ⟨trivial, trivial, trivial⟩

theorem a66987 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66987 ⟨trivial, a66986, trivial⟩

theorem a66988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block1674.g66988 ⟨trivial, a66987, a66985, trivial, trivial, a66984, trivial⟩

theorem a66989 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1674.g66989 ⟨a66988, trivial, trivial⟩

theorem a66990 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1674.g66990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1674.g66991 ⟨a66990, a66989, trivial⟩

theorem a66992 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66992 ⟨trivial, a66991, trivial⟩

theorem a66993 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1674.g66993 ⟨trivial, trivial, trivial⟩

theorem a66994 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66994 ⟨trivial, a66993, trivial⟩

theorem a66995 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1674.g66995 ⟨trivial, a66994, trivial, trivial⟩

theorem a66996 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1674.g66996 ⟨trivial, trivial, a66995, trivial⟩

theorem a66997 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1674.g66997 ⟨trivial, a66996, trivial⟩

theorem a66998 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1674.g66998 ⟨trivial, a66997, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66999 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1674.g66999 ⟨a66998, a66992, trivial, trivial⟩

theorem a67000 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1675.g67000 ⟨trivial, trivial, trivial, trivial⟩

theorem a67001 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67001 ⟨trivial, a67000, trivial⟩

theorem a67002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1675.g67002 ⟨trivial, a67001, trivial, trivial⟩

theorem a67003 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1675.g67003 ⟨trivial, trivial, trivial, trivial⟩

theorem a67004 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1675.g67004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a67003, trivial⟩

theorem a67005 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1675.g67005 ⟨a67004, a67002, trivial, trivial⟩

theorem a67006 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1675.g67006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67007 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1675.g67007 ⟨trivial, trivial, trivial, trivial, trivial, a67006, trivial⟩

theorem a67008 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1675.g67008 ⟨a67007, trivial, a67005, trivial⟩

theorem a67009 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67009 ⟨trivial, a67008, trivial⟩

theorem a67010 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1675.g67010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67011 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1675.g67011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67012 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1675.g67012 ⟨trivial, trivial, trivial, a67011, trivial⟩

theorem a67013 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67013 ⟨trivial, a67012, trivial⟩

theorem a67014 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1675.g67014 ⟨trivial, a67013, trivial, trivial, trivial, trivial, trivial, a67010, trivial⟩

theorem a67015 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1675.g67015 ⟨a67014, a67009, trivial, trivial, trivial⟩

theorem a67016 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1675.g67016 ⟨a67015, trivial⟩

theorem a67017 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1675.g67017 ⟨trivial, trivial, trivial, trivial⟩

theorem a67018 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1675.g67018 ⟨trivial, a67017, trivial, trivial⟩

theorem a67019 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1675.g67019 ⟨trivial, trivial, a67018, trivial⟩

theorem a67020 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67020 ⟨trivial, a67019, trivial⟩

theorem a67021 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1675.g67021 ⟨trivial, a67020, trivial, trivial, trivial⟩

theorem a67022 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1675.g67022 ⟨a67021, trivial⟩

theorem a67023 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1675.g67023 ⟨a67022, a67016, trivial, trivial, a66999, trivial⟩

theorem a67024 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1675.g67024 ⟨a67023, a66982, trivial, a66908, trivial⟩

theorem a67025 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1675.g67025 ⟨a67024, trivial, trivial⟩

theorem a67026 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1675.g67026 ⟨a67025, a66888, trivial⟩

theorem a67027 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1675.g67027 ⟨trivial, trivial, trivial, trivial⟩

theorem a67028 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1675.g67028 ⟨a67027, trivial, trivial⟩

theorem a67029 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67029 ⟨trivial, a67028, trivial⟩

theorem a67030 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1675.g67030 ⟨trivial, trivial, trivial⟩

theorem a67031 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67031 ⟨trivial, a67030, trivial⟩

theorem a67032 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1675.g67032 ⟨trivial, trivial, trivial, trivial⟩

theorem a67033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67033 ⟨trivial, a67032, trivial⟩

theorem a67034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67034 ⟨trivial, a67033, trivial⟩

theorem a67035 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1675.g67035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67036 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1675.g67036 ⟨a67035, a67034, trivial, trivial⟩

theorem a67037 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1675.g67037 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67038 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1675.g67038 ⟨a67037, a67036, trivial⟩

theorem a67039 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1675.g67039 ⟨trivial, a67038, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
