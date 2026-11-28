module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0072
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0073
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0074
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0075
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0016
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0017

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a2880 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0072.g2880 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2881 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0072.g2881 ⟨a2880, trivial, trivial⟩

theorem a2882 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0072.g2882 ⟨trivial, a2881, trivial⟩

theorem a2883 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0072.g2883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2884 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0072.g2884 ⟨a2883, a2882, a2879, trivial⟩

theorem a2885 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0072.g2885 ⟨trivial, trivial, trivial, trivial⟩

theorem a2886 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0072.g2886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2887 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block0072.g2887 ⟨a2886, trivial, trivial, trivial, trivial, trivial⟩

theorem a2888 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0072.g2888 ⟨a2887, trivial, trivial⟩

theorem a2889 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0072.g2889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2890 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0072.g2890 ⟨a2889, trivial, a2888, trivial⟩

theorem a2891 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0072.g2891 ⟨trivial, a2890, trivial⟩

theorem a2892 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0072.g2892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2893 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0072.g2893 ⟨trivial, trivial, trivial⟩

theorem a2894 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0072.g2894 ⟨trivial, a2893, trivial⟩

theorem a2895 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0072.g2895 ⟨trivial, a2894, trivial⟩

theorem a2896 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0072.g2896 ⟨trivial, a2895, trivial, trivial⟩

theorem a2897 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0072.g2897 ⟨trivial, trivial, trivial, a2896, trivial⟩

theorem a2898 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0072.g2898 ⟨trivial, a2897, trivial⟩

theorem a2899 : GoodAt (mkPar 11 5) tab11 [0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0072.g2899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2900 : GoodAt (mkPar 11 5) tab11 [7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0072.g2900 ⟨trivial, a2899, trivial⟩

theorem a2901 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block0072.g2901 ⟨trivial, a2900, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2902 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0072.g2902 ⟨a2901, a2898, trivial, trivial, trivial, trivial, a2892, trivial⟩

theorem a2903 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block0072.g2903 ⟨a2902, a2891, a2885, a2884, trivial⟩

theorem a2904 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0072.g2904 ⟨trivial, trivial, trivial⟩

theorem a2905 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0072.g2905 ⟨trivial, a2904, trivial⟩

theorem a2906 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0072.g2906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2907 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0072.g2907 ⟨a2906, a2905, trivial, trivial, trivial⟩

theorem a2908 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0072.g2908 ⟨a2907, trivial, trivial⟩

theorem a2909 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0072.g2909 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2910 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0072.g2910 ⟨a2909, a2908, trivial⟩

theorem a2911 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0072.g2911 ⟨trivial, trivial, trivial⟩

theorem a2912 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0072.g2912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2913 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block0072.g2913 ⟨a2912, trivial, trivial, trivial, trivial, a2911, trivial⟩

theorem a2914 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0072.g2914 ⟨a2913, trivial, trivial⟩

theorem a2915 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0072.g2915 ⟨trivial, trivial, trivial, trivial⟩

theorem a2916 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0072.g2916 ⟨trivial, trivial, trivial, trivial, a2915, trivial⟩

theorem a2917 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0072.g2917 ⟨a2916, a2914, trivial⟩

theorem a2918 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0072.g2918 ⟨trivial, a2917, trivial⟩

theorem a2919 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0072.g2919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2920 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0073.g2920 ⟨a2919, trivial, trivial⟩

theorem a2921 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0073.g2921 ⟨trivial, trivial, a2920, trivial⟩

theorem a2922 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0073.g2922 ⟨trivial, trivial, trivial, trivial⟩

theorem a2923 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0073.g2923 ⟨trivial, trivial, trivial⟩

theorem a2924 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2924 ⟨trivial, a2923, trivial⟩

theorem a2925 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0073.g2925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2926 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0073.g2926 ⟨a2925, a2924, trivial, trivial⟩

theorem a2927 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0073.g2927 ⟨trivial, trivial, a2926, trivial⟩

theorem a2928 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2928 ⟨trivial, a2927, trivial⟩

theorem a2929 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0073.g2929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2930 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2930 ⟨trivial, a2929, trivial⟩

theorem a2931 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block0073.g2931 ⟨trivial, a2930, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2932 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0073.g2932 ⟨a2931, a2928, a2922, trivial, trivial, a2921, trivial⟩

theorem a2933 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0073.g2933 ⟨a2932, a2918, a2910, trivial⟩

theorem a2934 : GoodAt (mkPar 11 5) tab11 [0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0073.g2934 ⟨trivial, trivial, trivial, trivial⟩

theorem a2935 : GoodAt (mkPar 11 5) tab11 [1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2935 ⟨trivial, a2934, trivial⟩

theorem a2936 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0073.g2936 ⟨a2935, a2933, trivial⟩

theorem a2937 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0073.g2937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2938 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0073.g2938 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2939 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2939 ⟨trivial, a2938, trivial⟩

theorem a2940 : GoodAt (mkPar 11 5) tab11 [4, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0073.g2940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2941 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0073.g2941 ⟨a2940, a2939, trivial, trivial, a2937, trivial⟩

theorem a2942 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0073.g2942 ⟨trivial, trivial, trivial, trivial⟩

theorem a2943 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0073.g2943 ⟨trivial, trivial, trivial⟩

theorem a2944 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2944 ⟨trivial, a2943, trivial⟩

theorem a2945 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2945 ⟨trivial, a2944, trivial⟩

theorem a2946 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0073.g2946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2947 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0073.g2947 ⟨a2946, a2945, trivial, trivial⟩

theorem a2948 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2948 ⟨trivial, a2947, trivial⟩

theorem a2949 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0073.g2949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2950 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0073.g2950 ⟨a2949, a2948, a2942, trivial⟩

theorem a2951 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0073.g2951 ⟨trivial, trivial, trivial, trivial⟩

theorem a2952 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0073.g2952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2953 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0073.g2953 ⟨a2952, a2951, trivial, trivial⟩

theorem a2954 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0073.g2954 ⟨trivial, trivial, a2953, trivial⟩

theorem a2955 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2955 ⟨trivial, a2954, trivial⟩

theorem a2956 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0073.g2956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2957 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0073.g2957 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2958 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0073.g2958 ⟨trivial, a2957, trivial⟩

theorem a2959 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0073.g2959 ⟨trivial, a2958, trivial, trivial, trivial, trivial, a2956, trivial⟩

theorem a2960 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0074.g2960 ⟨a2959, a2955, trivial, a2950, trivial⟩

theorem a2961 : GoodAt (mkPar 11 5) tab11 [6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2961 ⟨trivial, a2960, trivial⟩

theorem a2962 : GoodAt (mkPar 11 5) tab11 [0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0074.g2962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2963 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0074.g2963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2964 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2964 ⟨trivial, a2963, trivial⟩

theorem a2965 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0074.g2965 ⟨trivial, a2964, trivial, trivial, trivial⟩

theorem a2966 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0074.g2966 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2967 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2967 ⟨trivial, a2966, trivial⟩

theorem a2968 : GoodAt (mkPar 11 5) tab11 [0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block0074.g2968 ⟨trivial, a2967, trivial, trivial, a2965, trivial⟩

theorem a2969 : GoodAt (mkPar 11 5) tab11 [6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2969 ⟨trivial, a2968, trivial⟩

theorem a2970 : GoodAt (mkPar 11 5) tab11 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0074.g2970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2971 : GoodAt (mkPar 11 5) tab11 [6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0074.g2971 ⟨a2970, trivial⟩

theorem a2972 : GoodAt (mkPar 11 5) tab11 [7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 63 Block0074.g2972 ⟨a2971, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2973 : GoodAt (mkPar 11 5) tab11 [7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0074.g2973 ⟨a2972, a2969, trivial, trivial, trivial, trivial, trivial, a2962, trivial⟩

theorem a2974 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0074.g2974 ⟨a2973, a2961, trivial, trivial, trivial, trivial, trivial, a2941, trivial⟩

theorem a2975 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0074.g2975 ⟨a2974, a2936, trivial, trivial, trivial, trivial, a2903, trivial⟩

theorem a2976 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0074.g2976 ⟨a2975, a2874, trivial, trivial, a2783, trivial⟩

theorem a2977 : GoodAt (mkPar 11 5) tab11 [0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0074.g2977 ⟨a2976, a2711, trivial⟩

theorem a2978 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0074.g2978 ⟨trivial, trivial, trivial, trivial⟩

theorem a2979 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2979 ⟨trivial, a2978, trivial⟩

theorem a2980 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0074.g2980 ⟨a2979, trivial⟩

theorem a2981 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2981 ⟨trivial, a2980, trivial⟩

theorem a2982 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0074.g2982 ⟨a2981, trivial⟩

theorem a2983 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0074.g2983 ⟨a2982, trivial⟩

theorem a2984 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2984 ⟨trivial, a2983, trivial⟩

theorem a2985 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0074.g2985 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2986 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0074.g2986 ⟨a2985, trivial, trivial, trivial, trivial⟩

theorem a2987 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0074.g2987 ⟨a2986, a2984, trivial⟩

theorem a2988 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0074.g2988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2989 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0074.g2989 ⟨a2988, trivial, trivial, trivial⟩

theorem a2990 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0074.g2990 ⟨trivial, trivial, trivial⟩

theorem a2991 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0074.g2991 ⟨trivial, a2990, trivial, trivial, trivial, trivial⟩

theorem a2992 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0074.g2992 ⟨a2991, trivial, trivial⟩

theorem a2993 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2993 ⟨trivial, a2992, trivial⟩

theorem a2994 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0074.g2994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2995 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0074.g2995 ⟨trivial, trivial, trivial, trivial⟩

theorem a2996 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0074.g2996 ⟨trivial, a2995, trivial⟩

theorem a2997 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0074.g2997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2998 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0074.g2998 ⟨a2997, a2996, trivial, trivial, trivial, trivial, a2994, trivial⟩

theorem a2999 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0074.g2999 ⟨a2998, a2993, trivial, trivial, a2989, trivial⟩

theorem a3000 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0075.g3000 ⟨a2999, a2987, trivial⟩

theorem a3001 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0075.g3001 ⟨trivial, trivial, trivial⟩

theorem a3002 : GoodAt (mkPar 11 5) tab11 [1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3002 ⟨trivial, a3001, trivial⟩

theorem a3003 : GoodAt (mkPar 11 5) tab11 [1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0075.g3003 ⟨a3002, a3000, trivial⟩

theorem a3004 : GoodAt (mkPar 11 5) tab11 [3, 1] :=
  good_split _ _ 300 _ 2 0 Block0075.g3004 ⟨a3003, a2977, trivial⟩

theorem a3005 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0075.g3005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3006 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3006 ⟨trivial, a3005, trivial⟩

theorem a3007 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3007 ⟨trivial, a3006, trivial⟩

theorem a3008 : GoodAt (mkPar 11 5) tab11 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0075.g3008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3009 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0075.g3009 ⟨a3008, a3007, trivial, trivial, trivial⟩

theorem a3010 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3010 ⟨trivial, a3009, trivial⟩

theorem a3011 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0075.g3011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3012 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0075.g3012 ⟨a3011, a3010, trivial, trivial⟩

theorem a3013 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0075.g3013 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3014 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0075.g3014 ⟨a3013, a3012, trivial⟩

theorem a3015 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0075.g3015 ⟨a3014, trivial⟩

theorem a3016 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0075.g3016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3017 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3017 ⟨trivial, a3016, trivial⟩

theorem a3018 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0075.g3018 ⟨trivial, a3017, trivial, trivial⟩

theorem a3019 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3019 ⟨trivial, a3018, trivial⟩

theorem a3020 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0075.g3020 ⟨a3019, trivial⟩

theorem a3021 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0075.g3021 ⟨a3020, a3015, trivial⟩

theorem a3022 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0075.g3022 ⟨a3021, trivial⟩

theorem a3023 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0075.g3023 ⟨a3022, trivial⟩

theorem a3024 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0075.g3024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3025 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0075.g3025 ⟨a3024, trivial, trivial, trivial⟩

theorem a3026 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3026 ⟨trivial, a3025, trivial⟩

theorem a3027 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0075.g3027 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3028 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3028 ⟨trivial, a3027, trivial⟩

theorem a3029 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0075.g3029 ⟨trivial, a3028, trivial, trivial, trivial, trivial, trivial⟩

theorem a3030 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0075.g3030 ⟨a3029, a3026, trivial, trivial, trivial⟩

theorem a3031 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0075.g3031 ⟨a3030, trivial, trivial⟩

theorem a3032 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0075.g3032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3033 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0075.g3033 ⟨a3032, trivial, trivial, trivial, trivial⟩

theorem a3034 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0075.g3034 ⟨a3033, a3031, trivial⟩

theorem a3035 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0075.g3035 ⟨trivial, trivial, trivial, trivial⟩

theorem a3036 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0075.g3036 ⟨trivial, trivial, trivial, trivial⟩

theorem a3037 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3037 ⟨trivial, a3036, trivial⟩

theorem a3038 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0075.g3038 ⟨trivial, a3037, trivial, trivial⟩

theorem a3039 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0075.g3039 ⟨trivial, a3038, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
