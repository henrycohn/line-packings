module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0076
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0077
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0078
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0079
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0018

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a3040 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3040 ⟨a3039, a3033, trivial⟩

theorem a3041 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3041 ⟨trivial, a3040, trivial⟩

theorem a3042 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3042 ⟨trivial, trivial, trivial, trivial⟩

theorem a3043 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3043 ⟨a3042, a3041, trivial⟩

theorem a3044 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0076.g3044 ⟨trivial, trivial, trivial⟩

theorem a3045 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3045 ⟨trivial, trivial, trivial, trivial⟩

theorem a3046 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0076.g3046 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3047 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3047 ⟨a3046, a3045, trivial⟩

theorem a3048 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3048 ⟨trivial, trivial, trivial, trivial⟩

theorem a3049 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0076.g3049 ⟨trivial, trivial, trivial, trivial, trivial, a3048, trivial⟩

theorem a3050 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0076.g3050 ⟨a3049, trivial, trivial, trivial, a3047, trivial⟩

theorem a3051 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3051 ⟨a3050, a3044, trivial⟩

theorem a3052 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0076.g3052 ⟨trivial, trivial, trivial⟩

theorem a3053 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0076.g3053 ⟨trivial, trivial, trivial⟩

theorem a3054 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3054 ⟨trivial, a3053, trivial⟩

theorem a3055 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3055 ⟨trivial, trivial, trivial, trivial⟩

theorem a3056 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3056 ⟨trivial, trivial, trivial, trivial⟩

theorem a3057 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3057 ⟨trivial, a3056, trivial⟩

theorem a3058 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0076.g3058 ⟨trivial, a3057, trivial, trivial, trivial, trivial, a3055, trivial⟩

theorem a3059 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0076.g3059 ⟨a3058, a3054, a3052, trivial⟩

theorem a3060 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3060 ⟨trivial, trivial, trivial, trivial⟩

theorem a3061 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3061 ⟨trivial, trivial, trivial, trivial⟩

theorem a3062 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3062 ⟨trivial, a3061, trivial⟩

theorem a3063 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0076.g3063 ⟨trivial, a3062, a3060, trivial⟩

theorem a3064 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0076.g3064 ⟨trivial, trivial, trivial⟩

theorem a3065 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0076.g3065 ⟨trivial, a3064, trivial, trivial, trivial⟩

theorem a3066 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3066 ⟨trivial, trivial, trivial, trivial⟩

theorem a3067 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0076.g3067 ⟨trivial, trivial, a3066, trivial, trivial, trivial, a3065, trivial⟩

theorem a3068 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 22 Block0076.g3068 ⟨a3067, trivial, a3063, trivial, trivial, a3059, trivial⟩

theorem a3069 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3069 ⟨a3068, a3051, trivial⟩

theorem a3070 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0076.g3070 ⟨trivial, a3069, trivial⟩

theorem a3071 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0076.g3071 ⟨trivial, trivial, trivial⟩

theorem a3072 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0076.g3072 ⟨a3071, trivial⟩

theorem a3073 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0076.g3073 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3074 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0076.g3074 ⟨a3073, a3072, trivial⟩

theorem a3075 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3075 ⟨trivial, trivial, trivial, trivial⟩

theorem a3076 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0076.g3076 ⟨trivial, trivial, trivial, trivial, trivial, a3075, trivial⟩

theorem a3077 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0076.g3077 ⟨a3076, trivial, a3074, trivial⟩

theorem a3078 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3078 ⟨trivial, trivial, trivial, trivial⟩

theorem a3079 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0076.g3079 ⟨trivial, trivial, trivial, trivial⟩

theorem a3080 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3080 ⟨trivial, a3079, trivial⟩

theorem a3081 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0077.g3081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3082 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0077.g3082 ⟨a3081, a3080, a3078, trivial⟩

theorem a3083 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3083 ⟨trivial, a3082, trivial⟩

theorem a3084 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3084 ⟨trivial, a3083, trivial⟩

theorem a3085 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0077.g3085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3086 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0077.g3086 ⟨a3085, trivial, trivial⟩

theorem a3087 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3087 ⟨trivial, trivial, trivial, trivial⟩

theorem a3088 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0077.g3088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3087, trivial⟩

theorem a3089 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0077.g3089 ⟨a3088, trivial, a3086, trivial⟩

theorem a3090 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3090 ⟨trivial, a3089, trivial⟩

theorem a3091 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3091 ⟨trivial, trivial, trivial, trivial⟩

theorem a3092 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0077.g3092 ⟨trivial, trivial, trivial, a3091, trivial⟩

theorem a3093 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0077.g3093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3094 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3094 ⟨trivial, a3093, trivial⟩

theorem a3095 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3095 ⟨trivial, a3094, trivial⟩

theorem a3096 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0077.g3096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3097 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3097 ⟨trivial, a3096, trivial⟩

theorem a3098 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0077.g3098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3099 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0077.g3099 ⟨a3098, a3097, a3095, trivial, trivial, trivial, a3092, trivial⟩

theorem a3100 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0077.g3100 ⟨a3099, a3090, a3084, trivial, trivial, trivial, a3077, trivial⟩

theorem a3101 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0077.g3101 ⟨a3100, a3070, a3043, trivial, trivial⟩

theorem a3102 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0077.g3102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3103 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3103 ⟨trivial, a3102, trivial⟩

theorem a3104 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0077.g3104 ⟨a3103, a3101, trivial⟩

theorem a3105 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0077.g3105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3106 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0077.g3106 ⟨trivial, trivial, trivial, a3105, trivial⟩

theorem a3107 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0077.g3107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3108 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0077.g3108 ⟨a3107, trivial, trivial⟩

theorem a3109 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3109 ⟨trivial, a3108, trivial⟩

theorem a3110 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0077.g3110 ⟨trivial, a3109, trivial, trivial, trivial⟩

theorem a3111 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3111 ⟨trivial, trivial, trivial, trivial⟩

theorem a3112 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0077.g3112 ⟨trivial, trivial, a3111, trivial⟩

theorem a3113 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0077.g3113 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3114 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0077.g3114 ⟨a3113, a3112, trivial⟩

theorem a3115 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3115 ⟨trivial, trivial, trivial, trivial⟩

theorem a3116 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0077.g3116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3115, trivial⟩

theorem a3117 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0077.g3117 ⟨a3116, a3114, trivial⟩

theorem a3118 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0077.g3118 ⟨trivial, a3117, trivial⟩

theorem a3119 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0077.g3119 ⟨trivial, trivial, trivial, trivial⟩

theorem a3120 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0078.g3120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3121 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 4, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0078.g3121 ⟨trivial, trivial, trivial⟩

theorem a3122 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0078.g3122 ⟨trivial, trivial, a3121, trivial⟩

theorem a3123 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3123 ⟨trivial, a3122, trivial⟩

theorem a3124 : GoodAt (mkPar 10 4) tab10 [8, 4, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0078.g3124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3125 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 110 Block0078.g3125 ⟨a3124, a3123, trivial, trivial, a3120, trivial, trivial, trivial, a3119, trivial⟩

theorem a3126 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0078.g3126 ⟨a3125, a3118, a3110, a3106, trivial, trivial⟩

theorem a3127 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0078.g3127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3128 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0078.g3128 ⟨trivial, trivial, a3127, trivial⟩

theorem a3129 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0078.g3129 ⟨trivial, trivial, trivial, trivial⟩

theorem a3130 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0078.g3130 ⟨trivial, trivial, trivial, trivial⟩

theorem a3131 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0078.g3131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3132 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0078.g3132 ⟨a3131, a3130, trivial⟩

theorem a3133 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0078.g3133 ⟨trivial, trivial, trivial, trivial⟩

theorem a3134 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0078.g3134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3133, trivial⟩

theorem a3135 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0078.g3135 ⟨a3134, trivial, a3132, trivial⟩

theorem a3136 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3136 ⟨trivial, a3135, trivial⟩

theorem a3137 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0078.g3137 ⟨trivial, trivial, trivial, trivial⟩

theorem a3138 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0078.g3138 ⟨trivial, trivial, trivial, a3137, trivial⟩

theorem a3139 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3139 ⟨trivial, a3138, trivial⟩

theorem a3140 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0078.g3140 ⟨trivial, a3139, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3141 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0078.g3141 ⟨a3140, a3136, trivial, a3129, trivial, trivial⟩

theorem a3142 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3142 ⟨trivial, a3141, trivial⟩

theorem a3143 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0078.g3143 ⟨trivial, trivial, trivial, trivial⟩

theorem a3144 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3144 ⟨trivial, a3143, trivial⟩

theorem a3145 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0078.g3145 ⟨trivial, a3144, trivial, trivial, trivial, trivial, trivial⟩

theorem a3146 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 5, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0078.g3146 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3147 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3147 ⟨trivial, a3146, trivial⟩

theorem a3148 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0078.g3148 ⟨trivial, a3147, trivial, trivial, trivial, trivial, trivial⟩

theorem a3149 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3149 ⟨trivial, a3148, trivial⟩

theorem a3150 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0078.g3150 ⟨trivial, a3149, trivial, trivial, trivial, trivial, a3145, trivial⟩

theorem a3151 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0078.g3151 ⟨a3150, a3142, a3128, trivial, trivial, a3126, trivial⟩

theorem a3152 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0078.g3152 ⟨a3151, a3104, a3030, trivial⟩

theorem a3153 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0078.g3153 ⟨trivial, trivial, trivial⟩

theorem a3154 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0078.g3154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3155 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0078.g3155 ⟨a3154, a3153, trivial⟩

theorem a3156 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0078.g3156 ⟨trivial, a3155, trivial⟩

theorem a3157 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0078.g3157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3158 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0078.g3158 ⟨a3157, a3156, trivial, trivial, trivial⟩

theorem a3159 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0078.g3159 ⟨trivial, trivial, trivial⟩

theorem a3160 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3160 ⟨trivial, a3159, trivial⟩

theorem a3161 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0079.g3161 ⟨trivial, a3160, trivial, trivial, trivial⟩

theorem a3162 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3162 ⟨trivial, a3161, trivial⟩

theorem a3163 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0079.g3163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3164 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0079.g3164 ⟨a3163, a3162, a3158, trivial⟩

theorem a3165 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3165 ⟨trivial, a3164, trivial⟩

theorem a3166 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0079.g3166 ⟨a3165, a3152, trivial⟩

theorem a3167 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0079.g3167 ⟨trivial, trivial, trivial⟩

theorem a3168 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3168 ⟨trivial, a3167, trivial⟩

theorem a3169 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0079.g3169 ⟨trivial, trivial, a3168, trivial⟩

theorem a3170 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0079.g3170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3171 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0079.g3171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3172 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0079.g3172 ⟨a3171, trivial, trivial, a3170, trivial⟩

theorem a3173 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0079.g3173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3174 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0079.g3174 ⟨trivial, trivial, trivial, trivial⟩

theorem a3175 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0079.g3175 ⟨trivial, a3174, trivial, trivial, trivial, a3173, trivial⟩

theorem a3176 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0079.g3176 ⟨a3175, a3172, trivial⟩

theorem a3177 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0079.g3177 ⟨trivial, trivial, trivial, trivial⟩

theorem a3178 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0079.g3178 ⟨trivial, trivial, trivial, trivial, trivial, a3177, trivial⟩

theorem a3179 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0079.g3179 ⟨a3178, a3176, trivial⟩

theorem a3180 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3180 ⟨trivial, a3179, trivial⟩

theorem a3181 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0079.g3181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3182 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3182 ⟨trivial, a3181, trivial⟩

theorem a3183 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3183 ⟨trivial, a3182, trivial⟩

theorem a3184 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0079.g3184 ⟨trivial, trivial, trivial⟩

theorem a3185 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0079.g3185 ⟨trivial, trivial, a3184, trivial⟩

theorem a3186 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3186 ⟨trivial, a3185, trivial⟩

theorem a3187 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0079.g3187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3188 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0079.g3188 ⟨a3187, a3186, trivial, trivial, trivial, trivial, a3183, trivial⟩

theorem a3189 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0079.g3189 ⟨a3188, a3180, a3169, trivial, trivial⟩

theorem a3190 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0079.g3190 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3191 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0079.g3191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3192 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0079.g3192 ⟨a3191, trivial, trivial, trivial⟩

theorem a3193 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0079.g3193 ⟨trivial, trivial, a3192, trivial⟩

theorem a3194 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0079.g3194 ⟨trivial, trivial, trivial⟩

theorem a3195 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0079.g3195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3196 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0079.g3196 ⟨a3195, trivial, trivial⟩

theorem a3197 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0079.g3197 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3198 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0079.g3198 ⟨a3197, a3196, trivial⟩

theorem a3199 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0079.g3199 ⟨trivial, a3198, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
