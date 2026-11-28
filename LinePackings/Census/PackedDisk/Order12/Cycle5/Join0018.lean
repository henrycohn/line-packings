module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0072
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0073
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0074
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0075
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0017

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a2880 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0072.g2880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2881 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2881 ⟨trivial, a2880, trivial⟩

theorem a2882 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0072.g2882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2883 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0072.g2883 ⟨a2882, a2881, trivial, trivial, trivial⟩

theorem a2884 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0072.g2884 ⟨a2883, a2879, trivial⟩

theorem a2885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0072.g2885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2886 ⟨trivial, a2885, trivial⟩

theorem a2887 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0072.g2887 ⟨trivial, trivial, trivial, trivial⟩

theorem a2888 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0072.g2888 ⟨trivial, trivial, trivial, trivial, trivial, a2887, trivial⟩

theorem a2889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0072.g2889 ⟨a2888, trivial, trivial, a2886, trivial⟩

theorem a2890 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0072.g2890 ⟨a2889, a2884, trivial⟩

theorem a2891 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0072.g2891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2892 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0072.g2892 ⟨a2891, trivial, trivial⟩

theorem a2893 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0072.g2893 ⟨trivial, trivial, trivial⟩

theorem a2894 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2894 ⟨trivial, a2893, trivial⟩

theorem a2895 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0072.g2895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0072.g2896 ⟨a2895, a2894, a2892, trivial⟩

theorem a2897 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0072.g2897 ⟨trivial, trivial, trivial, trivial⟩

theorem a2898 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2898 ⟨trivial, a2897, trivial⟩

theorem a2899 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2899 ⟨trivial, a2898, trivial⟩

theorem a2900 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0072.g2900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2901 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0072.g2901 ⟨trivial, trivial, trivial, trivial⟩

theorem a2902 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2902 ⟨trivial, a2901, trivial⟩

theorem a2903 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0072.g2903 ⟨trivial, a2902, trivial, trivial, trivial, trivial, a2900, trivial⟩

theorem a2904 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0072.g2904 ⟨a2903, a2899, trivial, trivial, a2896, trivial⟩

theorem a2905 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0072.g2905 ⟨a2904, a2890, trivial⟩

theorem a2906 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0072.g2906 ⟨trivial, trivial, trivial⟩

theorem a2907 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0072.g2907 ⟨a2906, a2905, trivial⟩

theorem a2908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0072.g2908 ⟨trivial, trivial, trivial, trivial⟩

theorem a2909 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2909 ⟨trivial, a2908, trivial⟩

theorem a2910 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0072.g2910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2911 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0072.g2911 ⟨a2910, a2909, trivial, trivial⟩

theorem a2912 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2912 ⟨trivial, a2911, trivial⟩

theorem a2913 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0072.g2913 ⟨trivial, trivial, trivial, trivial⟩

theorem a2914 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2914 ⟨trivial, a2913, trivial⟩

theorem a2915 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2915 ⟨trivial, a2914, trivial⟩

theorem a2916 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0072.g2916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2917 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2917 ⟨trivial, a2916, trivial⟩

theorem a2918 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0072.g2918 ⟨trivial, trivial, trivial, trivial⟩

theorem a2919 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0072.g2919 ⟨trivial, a2918, trivial⟩

theorem a2920 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0073.g2920 ⟨trivial, a2919, trivial, trivial, trivial, a2917, trivial⟩

theorem a2921 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0073.g2921 ⟨a2920, a2915, a2912, trivial⟩

theorem a2922 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0073.g2922 ⟨trivial, trivial, trivial⟩

theorem a2923 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0073.g2923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2924 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0073.g2924 ⟨a2923, trivial, a2922, trivial⟩

theorem a2925 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2925 ⟨trivial, a2924, trivial⟩

theorem a2926 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0073.g2926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2927 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0073.g2927 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2928 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2928 ⟨trivial, a2927, trivial⟩

theorem a2929 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0073.g2929 ⟨trivial, a2928, trivial, trivial, trivial, trivial, a2926, trivial⟩

theorem a2930 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0073.g2930 ⟨a2929, a2925, trivial, a2921, trivial⟩

theorem a2931 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0073.g2931 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2932 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0073.g2932 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2933 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2933 ⟨trivial, a2932, trivial⟩

theorem a2934 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0073.g2934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2935 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0073.g2935 ⟨trivial, trivial, trivial, trivial, trivial, a2934, trivial⟩

theorem a2936 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0073.g2936 ⟨a2935, a2933, a2931, trivial⟩

theorem a2937 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2937 ⟨trivial, a2936, trivial⟩

theorem a2938 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0073.g2938 ⟨trivial, trivial, trivial, trivial⟩

theorem a2939 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0073.g2939 ⟨a2938, a2937, trivial⟩

theorem a2940 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0073.g2940 ⟨trivial, trivial, trivial, trivial⟩

theorem a2941 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0073.g2941 ⟨a2940, a2939, trivial⟩

theorem a2942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0073.g2942 ⟨trivial, trivial, trivial, trivial⟩

theorem a2943 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2943 ⟨trivial, a2942, trivial⟩

theorem a2944 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0073.g2944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2945 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0073.g2945 ⟨a2944, a2943, trivial, trivial⟩

theorem a2946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0073.g2946 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2947 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0073.g2947 ⟨a2946, a2945, trivial⟩

theorem a2948 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2948 ⟨trivial, a2947, trivial⟩

theorem a2949 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2949 ⟨trivial, a2948, trivial⟩

theorem a2950 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0073.g2950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2951 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2951 ⟨trivial, a2950, trivial⟩

theorem a2952 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0073.g2952 ⟨trivial, trivial, trivial⟩

theorem a2953 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0073.g2953 ⟨trivial, trivial, trivial, trivial, a2952, trivial⟩

theorem a2954 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0073.g2954 ⟨a2953, a2951, trivial⟩

theorem a2955 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0073.g2955 ⟨trivial, trivial, trivial⟩

theorem a2956 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2956 ⟨trivial, a2955, trivial⟩

theorem a2957 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0073.g2957 ⟨trivial, a2956, trivial⟩

theorem a2958 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0073.g2958 ⟨trivial, trivial, trivial, trivial⟩

theorem a2959 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0073.g2959 ⟨trivial, trivial, trivial, trivial⟩

theorem a2960 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2960 ⟨trivial, a2959, trivial⟩

theorem a2961 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0074.g2961 ⟨trivial, a2960, trivial, trivial, trivial, a2958, trivial⟩

theorem a2962 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0074.g2962 ⟨a2961, a2957, a2954, trivial⟩

theorem a2963 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2963 ⟨trivial, a2962, trivial⟩

theorem a2964 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0074.g2964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2965 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2965 ⟨trivial, a2964, trivial⟩

theorem a2966 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0074.g2966 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2967 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2967 ⟨trivial, a2966, trivial⟩

theorem a2968 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2968 ⟨trivial, a2967, trivial⟩

theorem a2969 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0074.g2969 ⟨trivial, a2968, trivial, a2965, trivial⟩

theorem a2970 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0074.g2970 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2971 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2971 ⟨trivial, a2970, trivial⟩

theorem a2972 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0074.g2972 ⟨trivial, a2971, trivial, trivial, a2969, trivial⟩

theorem a2973 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0074.g2973 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2974 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0074.g2974 ⟨a2973, trivial⟩

theorem a2975 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2975 ⟨trivial, a2974, trivial⟩

theorem a2976 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2976 ⟨trivial, a2975, trivial⟩

theorem a2977 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0074.g2977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2978 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0074.g2978 ⟨trivial, trivial, a2977, trivial⟩

theorem a2979 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2979 ⟨trivial, a2978, trivial⟩

theorem a2980 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2980 ⟨trivial, a2979, trivial⟩

theorem a2981 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0074.g2981 ⟨trivial, trivial, trivial, trivial⟩

theorem a2982 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0074.g2982 ⟨trivial, trivial, trivial, trivial⟩

theorem a2983 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2983 ⟨trivial, a2982, trivial⟩

theorem a2984 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0074.g2984 ⟨trivial, a2983, trivial, a2981, trivial⟩

theorem a2985 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2985 ⟨trivial, a2984, trivial⟩

theorem a2986 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0074.g2986 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2987 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0074.g2987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2986, trivial⟩

theorem a2988 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0074.g2988 ⟨a2987, a2985, a2980, a2976, trivial, trivial, trivial, a2972, trivial⟩

theorem a2989 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0074.g2989 ⟨a2988, a2963, a2949, a2941, trivial, trivial, trivial, a2930, trivial⟩

theorem a2990 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0074.g2990 ⟨a2989, a2907, a2876, trivial, trivial, a2857, trivial⟩

theorem a2991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0074.g2991 ⟨a2990, trivial, trivial⟩

theorem a2992 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0074.g2992 ⟨trivial, trivial, trivial, trivial⟩

theorem a2993 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0074.g2993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2994 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0074.g2994 ⟨a2993, trivial, trivial, trivial, trivial, a2992, trivial⟩

theorem a2995 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0074.g2995 ⟨a2994, trivial, trivial⟩

theorem a2996 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0074.g2996 ⟨trivial, a2995, trivial⟩

theorem a2997 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0074.g2997 ⟨a2996, a2991, trivial⟩

theorem a2998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0074.g2998 ⟨trivial, trivial, trivial, trivial⟩

theorem a2999 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0074.g2999 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3000 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3000 ⟨trivial, a2999, trivial⟩

theorem a3001 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0075.g3001 ⟨trivial, a3000, trivial, trivial, trivial, a2998, trivial⟩

theorem a3002 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0075.g3002 ⟨a3001, trivial, trivial⟩

theorem a3003 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3003 ⟨trivial, a3002, trivial⟩

theorem a3004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0075.g3004 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3005 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0075.g3005 ⟨a3004, a3003, trivial⟩

theorem a3006 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0075.g3006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3007 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0075.g3007 ⟨a3006, trivial, a3005, trivial⟩

theorem a3008 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0075.g3008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3009 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0075.g3009 ⟨trivial, trivial, a3008, trivial⟩

theorem a3010 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3010 ⟨trivial, a3009, trivial⟩

theorem a3011 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0075.g3011 ⟨trivial, trivial, trivial⟩

theorem a3012 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0075.g3012 ⟨trivial, trivial, trivial⟩

theorem a3013 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3013 ⟨trivial, a3012, trivial⟩

theorem a3014 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0075.g3014 ⟨trivial, a3013, trivial, a3011, trivial⟩

theorem a3015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0075.g3015 ⟨trivial, trivial, trivial, trivial⟩

theorem a3016 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3016 ⟨trivial, a3015, trivial⟩

theorem a3017 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0075.g3017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0075.g3018 ⟨a3017, a3016, trivial, trivial⟩

theorem a3019 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3019 ⟨trivial, a3018, trivial⟩

theorem a3020 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3020 ⟨trivial, a3019, trivial⟩

theorem a3021 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0075.g3021 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3022 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0075.g3022 ⟨a3021, a3020, trivial⟩

theorem a3023 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3023 ⟨trivial, a3022, trivial⟩

theorem a3024 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0075.g3024 ⟨trivial, trivial, trivial, trivial⟩

theorem a3025 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3025 ⟨trivial, a3024, trivial⟩

theorem a3026 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0075.g3026 ⟨trivial, trivial, a3025, trivial⟩

theorem a3027 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0075.g3027 ⟨trivial, trivial, trivial, a3026, trivial⟩

theorem a3028 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0075.g3028 ⟨trivial, trivial, trivial, trivial⟩

theorem a3029 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3029 ⟨trivial, a3028, trivial⟩

theorem a3030 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0075.g3030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3031 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0075.g3031 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3032 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3032 ⟨trivial, a3031, trivial⟩

theorem a3033 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3033 ⟨trivial, a3032, trivial⟩

theorem a3034 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0075.g3034 ⟨trivial, trivial, a3033, trivial⟩

theorem a3035 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0075.g3035 ⟨trivial, a3034, trivial⟩

theorem a3036 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0075.g3036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3037 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 174 Block0075.g3037 ⟨a3036, a3035, trivial, a3030, trivial, a3029, trivial, trivial, trivial, a3027, trivial⟩

theorem a3038 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0075.g3038 ⟨a3037, a3023, a3014, a3010, trivial, trivial, a3007, trivial⟩

theorem a3039 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0075.g3039 ⟨a3038, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
