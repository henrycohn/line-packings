module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0076
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0077
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0078
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0079
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0015
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0016
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0017
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0018

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a3040 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0076.g3040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3041 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0076.g3041 ⟨a3040, a3039, trivial, trivial, trivial, trivial⟩

theorem a3042 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0076.g3042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3043 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3043 ⟨trivial, trivial, trivial, trivial⟩

theorem a3044 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0076.g3044 ⟨trivial, trivial, a3043, trivial⟩

theorem a3045 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0076.g3045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3046 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0076.g3046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3047 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3047 ⟨trivial, a3046, trivial⟩

theorem a3048 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0076.g3048 ⟨trivial, a3047, trivial, trivial⟩

theorem a3049 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0076.g3049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3050 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0076.g3050 ⟨a3049, a3048, trivial, a3045, trivial⟩

theorem a3051 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3051 ⟨trivial, a3050, trivial⟩

theorem a3052 : GoodAt (mkPar 11 4) tab11 [5, 0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0076.g3052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3053 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0076.g3053 ⟨a3052, a3051, a3044, a3042, trivial, trivial, trivial⟩

theorem a3054 : GoodAt (mkPar 11 4) tab11 [3, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0076.g3054 ⟨a3053, trivial⟩

theorem a3055 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0076.g3055 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3056 : GoodAt (mkPar 11 4) tab11 [4, 4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0076.g3056 ⟨a3055, trivial⟩

theorem a3057 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0076.g3057 ⟨a3056, a3054, trivial, trivial, a3041, trivial⟩

theorem a3058 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0076.g3058 ⟨a3057, a3035, trivial, trivial, a2987, trivial⟩

theorem a3059 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0076.g3059 ⟨a3058, a2956, a2812, trivial, a2803, trivial⟩

theorem a3060 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0076.g3060 ⟨a3059, a2719, trivial, trivial⟩

theorem a3061 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3061 ⟨a3060, a2439, trivial⟩

theorem a3062 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0076.g3062 ⟨trivial, trivial, trivial⟩

theorem a3063 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0076.g3063 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3064 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0076.g3064 ⟨a3063, trivial, trivial⟩

theorem a3065 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3065 ⟨a3064, a3062, trivial⟩

theorem a3066 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0076.g3066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3067 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0076.g3067 ⟨a3066, trivial, trivial⟩

theorem a3068 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3068 ⟨trivial, a3067, trivial⟩

theorem a3069 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3069 ⟨trivial, trivial, trivial, trivial⟩

theorem a3070 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3070 ⟨trivial, trivial, trivial, trivial⟩

theorem a3071 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3071 ⟨trivial, a3070, trivial⟩

theorem a3072 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0076.g3072 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3073 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0076.g3073 ⟨a3072, a3071, trivial, trivial, a3069, trivial⟩

theorem a3074 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0076.g3074 ⟨a3073, a3068, trivial, trivial⟩

theorem a3075 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3075 ⟨a3074, a3065, trivial⟩

theorem a3076 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0076.g3076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3077 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0076.g3077 ⟨a3076, trivial, trivial⟩

theorem a3078 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0076.g3078 ⟨a3077, trivial, trivial⟩

theorem a3079 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0076.g3079 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3080 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0077.g3080 ⟨a3079, trivial, trivial⟩

theorem a3081 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0077.g3081 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3082 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0077.g3082 ⟨a3081, trivial, trivial⟩

theorem a3083 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3083 ⟨trivial, a3082, trivial⟩

theorem a3084 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3084 ⟨trivial, trivial, trivial, trivial⟩

theorem a3085 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3085 ⟨trivial, trivial, trivial, trivial⟩

theorem a3086 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3086 ⟨trivial, a3085, trivial⟩

theorem a3087 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0077.g3087 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3088 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0077.g3088 ⟨a3087, a3086, trivial, trivial, a3084, trivial⟩

theorem a3089 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0077.g3089 ⟨a3088, a3083, trivial, a3080, trivial⟩

theorem a3090 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0077.g3090 ⟨a3089, a3078, trivial⟩

theorem a3091 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0077.g3091 ⟨trivial, trivial, trivial⟩

theorem a3092 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0077.g3092 ⟨a3091, a3090, trivial⟩

theorem a3093 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0077.g3093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3094 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0077.g3094 ⟨a3093, trivial, trivial⟩

theorem a3095 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0077.g3095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3096 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0077.g3096 ⟨a3095, trivial, trivial, trivial⟩

theorem a3097 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0077.g3097 ⟨a3096, a3094, trivial⟩

theorem a3098 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0077.g3098 ⟨trivial, trivial, trivial⟩

theorem a3099 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3099 ⟨trivial, a3098, trivial⟩

theorem a3100 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3100 ⟨trivial, trivial, trivial, trivial⟩

theorem a3101 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3101 ⟨trivial, a3100, trivial⟩

theorem a3102 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0077.g3102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3103 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0077.g3103 ⟨a3102, a3101, trivial, trivial, a3099, trivial⟩

theorem a3104 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0077.g3104 ⟨a3103, a3097, trivial⟩

theorem a3105 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3105 ⟨trivial, trivial, trivial, trivial⟩

theorem a3106 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0077.g3106 ⟨a3105, trivial, trivial⟩

theorem a3107 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0077.g3107 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3108 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0077.g3108 ⟨a3107, trivial, trivial⟩

theorem a3109 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3109 ⟨trivial, a3108, trivial⟩

theorem a3110 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0077.g3110 ⟨trivial, trivial, trivial⟩

theorem a3111 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3111 ⟨trivial, trivial, trivial, trivial⟩

theorem a3112 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3112 ⟨trivial, a3111, trivial⟩

theorem a3113 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0077.g3113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3114 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0077.g3114 ⟨a3113, a3112, trivial, trivial, a3110, trivial⟩

theorem a3115 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0077.g3115 ⟨a3114, a3109, a3106, trivial⟩

theorem a3116 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3116 ⟨trivial, a3115, trivial⟩

theorem a3117 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3117 ⟨trivial, trivial, trivial, trivial⟩

theorem a3118 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3118 ⟨trivial, a3117, trivial⟩

theorem a3119 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0077.g3119 ⟨trivial, trivial, trivial⟩

theorem a3120 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3120 ⟨trivial, a3119, trivial⟩

theorem a3121 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0078.g3121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3122 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0078.g3122 ⟨a3121, a3120, a3118, trivial⟩

theorem a3123 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0078.g3123 ⟨trivial, trivial, trivial⟩

theorem a3124 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0078.g3124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3125 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0078.g3125 ⟨a3124, a3123, trivial, trivial, trivial⟩

theorem a3126 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3126 ⟨trivial, a3125, trivial⟩

theorem a3127 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0078.g3127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3128 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0078.g3128 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3129 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3129 ⟨trivial, a3128, trivial⟩

theorem a3130 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0078.g3130 ⟨trivial, a3129, trivial, trivial, trivial, a3127, trivial⟩

theorem a3131 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0078.g3131 ⟨a3130, a3126, trivial, trivial, trivial, a3122, trivial⟩

theorem a3132 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0078.g3132 ⟨a3131, a3116, trivial, trivial, a3104, trivial⟩

theorem a3133 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0078.g3133 ⟨a3132, a3092, a3075, trivial⟩

theorem a3134 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0078.g3134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3135 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0078.g3135 ⟨a3134, trivial, trivial, trivial⟩

theorem a3136 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3136 ⟨trivial, a3135, trivial⟩

theorem a3137 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0078.g3137 ⟨a3136, a3133, trivial⟩

theorem a3138 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0078.g3138 ⟨trivial, trivial, trivial⟩

theorem a3139 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3139 ⟨trivial, a3138, trivial⟩

theorem a3140 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0078.g3140 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3141 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0078.g3141 ⟨a3140, a3139, trivial, trivial⟩

theorem a3142 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3142 ⟨trivial, a3141, trivial⟩

theorem a3143 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0078.g3143 ⟨trivial, trivial, trivial, trivial⟩

theorem a3144 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0078.g3144 ⟨a3143, a3142, trivial⟩

theorem a3145 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0078.g3145 ⟨a3144, a3137, trivial⟩

theorem a3146 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0078.g3146 ⟨trivial, trivial, trivial⟩

theorem a3147 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0078.g3147 ⟨trivial, trivial, trivial, trivial⟩

theorem a3148 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0078.g3148 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3149 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0078.g3149 ⟨a3148, a3147, trivial⟩

theorem a3150 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0078.g3150 ⟨trivial, trivial, trivial⟩

theorem a3151 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0078.g3151 ⟨trivial, trivial, trivial, trivial⟩

theorem a3152 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0078.g3152 ⟨trivial, trivial, trivial, a3151, trivial⟩

theorem a3153 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0078.g3153 ⟨a3152, a3150, trivial, a3149, trivial⟩

theorem a3154 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0078.g3154 ⟨a3153, a3146, trivial, trivial⟩

theorem a3155 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0078.g3155 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3156 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0078.g3156 ⟨a3155, trivial, trivial, trivial⟩

theorem a3157 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3157 ⟨trivial, a3156, trivial⟩

theorem a3158 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0078.g3158 ⟨trivial, trivial, trivial⟩

theorem a3159 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3159 ⟨trivial, a3158, trivial⟩

theorem a3160 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0079.g3160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3161 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0079.g3161 ⟨a3160, a3159, trivial, trivial, trivial⟩

theorem a3162 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0079.g3162 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3163 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3163 ⟨trivial, a3162, trivial⟩

theorem a3164 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0079.g3164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3165 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0079.g3165 ⟨trivial, trivial, trivial, trivial, a3164, trivial⟩

theorem a3166 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0079.g3166 ⟨a3165, a3163, trivial, trivial, a3161, trivial⟩

theorem a3167 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0079.g3167 ⟨a3166, a3157, trivial, trivial⟩

theorem a3168 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0079.g3168 ⟨a3167, a3154, trivial⟩

theorem a3169 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0079.g3169 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3170 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0079.g3170 ⟨a3169, trivial, trivial, trivial⟩

theorem a3171 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0079.g3171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3172 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0079.g3172 ⟨a3171, trivial, trivial⟩

theorem a3173 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3173 ⟨trivial, a3172, trivial⟩

theorem a3174 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0079.g3174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3175 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0079.g3175 ⟨a3174, trivial, trivial, trivial⟩

theorem a3176 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0079.g3176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3177 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3177 ⟨trivial, a3176, trivial⟩

theorem a3178 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0079.g3178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3179 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0079.g3179 ⟨a3178, a3177, trivial, trivial, a3175, trivial⟩

theorem a3180 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0079.g3180 ⟨a3179, a3173, a3170, trivial⟩

theorem a3181 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3181 ⟨trivial, a3180, trivial⟩

theorem a3182 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0079.g3182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3183 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0079.g3183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3184 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0079.g3184 ⟨a3183, trivial, trivial, trivial⟩

theorem a3185 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3185 ⟨trivial, a3184, trivial⟩

theorem a3186 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0079.g3186 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3187 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0079.g3187 ⟨a3186, a3185, a3182, trivial⟩

theorem a3188 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0079.g3188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3189 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0079.g3189 ⟨a3188, trivial, trivial, trivial, trivial⟩

theorem a3190 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3190 ⟨trivial, a3189, trivial⟩

theorem a3191 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0079.g3191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3192 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0079.g3192 ⟨a3191, a3190, trivial, trivial, trivial⟩

theorem a3193 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3193 ⟨trivial, a3192, trivial⟩

theorem a3194 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0079.g3194 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3195 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0079.g3195 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3196 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3196 ⟨trivial, a3195, trivial⟩

theorem a3197 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0079.g3197 ⟨trivial, a3196, trivial, trivial, trivial, a3194, trivial⟩

theorem a3198 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0079.g3198 ⟨a3197, a3193, trivial, trivial, trivial, a3187, trivial⟩

theorem a3199 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0079.g3199 ⟨a3198, a3181, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
