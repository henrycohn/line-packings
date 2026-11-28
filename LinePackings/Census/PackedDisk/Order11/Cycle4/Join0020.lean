module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0080
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0081
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0082
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0083
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0019

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a3200 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0080.g3200 ⟨a3199, a3168, trivial⟩

theorem a3201 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0080.g3201 ⟨trivial, trivial, trivial⟩

theorem a3202 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0080.g3202 ⟨trivial, a3201, trivial⟩

theorem a3203 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0080.g3203 ⟨trivial, trivial, trivial⟩

theorem a3204 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0080.g3204 ⟨trivial, trivial, trivial, trivial⟩

theorem a3205 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0080.g3205 ⟨trivial, a3204, trivial⟩

theorem a3206 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0080.g3206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3207 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0080.g3207 ⟨a3206, a3205, trivial, trivial, trivial, a3203, trivial⟩

theorem a3208 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0080.g3208 ⟨a3207, a3202, trivial, trivial, trivial⟩

theorem a3209 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0080.g3209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3210 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0080.g3210 ⟨trivial, a3209, trivial⟩

theorem a3211 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0080.g3211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3212 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0080.g3212 ⟨a3211, a3210, trivial, trivial, trivial⟩

theorem a3213 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0080.g3213 ⟨a3212, a3208, trivial⟩

theorem a3214 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0080.g3214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3215 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0080.g3215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3216 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0080.g3216 ⟨a3215, a3214, trivial⟩

theorem a3217 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0080.g3217 ⟨trivial, trivial, trivial, trivial⟩

theorem a3218 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0080.g3218 ⟨trivial, a3217, trivial⟩

theorem a3219 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0080.g3219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3220 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0080.g3220 ⟨a3219, a3218, trivial, trivial⟩

theorem a3221 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0080.g3221 ⟨trivial, a3220, trivial⟩

theorem a3222 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0080.g3222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3223 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0080.g3223 ⟨trivial, a3222, trivial⟩

theorem a3224 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0080.g3224 ⟨trivial, a3223, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3225 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0080.g3225 ⟨a3224, a3221, trivial, trivial, a3216, trivial⟩

theorem a3226 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0080.g3226 ⟨a3225, a3213, trivial⟩

theorem a3227 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0080.g3227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3228 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0080.g3228 ⟨a3227, trivial, trivial⟩

theorem a3229 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0080.g3229 ⟨trivial, a3228, trivial⟩

theorem a3230 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0080.g3230 ⟨trivial, a3229, trivial, trivial⟩

theorem a3231 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0080.g3231 ⟨trivial, trivial, trivial⟩

theorem a3232 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0080.g3232 ⟨trivial, a3231, trivial⟩

theorem a3233 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0080.g3233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3234 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0080.g3234 ⟨a3233, a3232, trivial, trivial, trivial, trivial⟩

theorem a3235 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0080.g3235 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3236 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0080.g3236 ⟨a3235, a3234, trivial⟩

theorem a3237 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0080.g3237 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3238 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0080.g3238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3239 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0080.g3239 ⟨a3238, a3237, trivial⟩

theorem a3240 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3240 ⟨trivial, a3239, trivial⟩

theorem a3241 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0081.g3241 ⟨trivial, trivial, trivial, trivial⟩

theorem a3242 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3242 ⟨trivial, a3241, trivial⟩

theorem a3243 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0081.g3243 ⟨trivial, a3242, trivial, trivial, trivial, trivial, trivial⟩

theorem a3244 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0081.g3244 ⟨a3243, a3240, a3236, trivial⟩

theorem a3245 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0081.g3245 ⟨trivial, trivial, trivial, trivial⟩

theorem a3246 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3246 ⟨trivial, a3245, trivial⟩

theorem a3247 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0081.g3247 ⟨trivial, a3246, trivial, trivial⟩

theorem a3248 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0081.g3248 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3249 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0081.g3249 ⟨trivial, trivial, a3248, trivial⟩

theorem a3250 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0081.g3250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3251 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0081.g3251 ⟨a3250, trivial, trivial, trivial⟩

theorem a3252 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3252 ⟨trivial, a3251, trivial⟩

theorem a3253 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0081.g3253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3254 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3254 ⟨trivial, a3253, trivial⟩

theorem a3255 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0081.g3255 ⟨trivial, a3254, trivial, trivial, trivial, trivial, trivial⟩

theorem a3256 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0081.g3256 ⟨a3255, a3252, trivial, a3249, trivial⟩

theorem a3257 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3257 ⟨trivial, a3256, trivial⟩

theorem a3258 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0081.g3258 ⟨trivial, trivial, trivial, trivial⟩

theorem a3259 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0081.g3259 ⟨trivial, trivial, trivial, trivial⟩

theorem a3260 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3260 ⟨trivial, a3259, trivial⟩

theorem a3261 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0081.g3261 ⟨trivial, a3260, trivial, a3258, trivial⟩

theorem a3262 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0081.g3262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3263 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3263 ⟨trivial, a3262, trivial⟩

theorem a3264 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0081.g3264 ⟨trivial, a3263, trivial, trivial, trivial, trivial⟩

theorem a3265 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3265 ⟨trivial, a3264, trivial⟩

theorem a3266 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0081.g3266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3267 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0081.g3267 ⟨a3266, a3265, trivial, trivial, trivial, trivial, a3261, trivial⟩

theorem a3268 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0081.g3268 ⟨a3267, a3257, trivial, a3247, trivial, trivial, a3244, trivial⟩

theorem a3269 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0081.g3269 ⟨a3268, a3230, trivial, a3226, trivial⟩

theorem a3270 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0081.g3270 ⟨a3269, a3200, trivial⟩

theorem a3271 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0081.g3271 ⟨trivial, trivial, trivial⟩

theorem a3272 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0081.g3272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3273 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0081.g3273 ⟨a3272, trivial, trivial, trivial, trivial⟩

theorem a3274 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0081.g3274 ⟨a3273, a3271, trivial⟩

theorem a3275 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0081.g3275 ⟨trivial, a3274, trivial⟩

theorem a3276 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0081.g3276 ⟨a3275, a3270, trivial⟩

theorem a3277 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0081.g3277 ⟨trivial, trivial, trivial⟩

theorem a3278 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0081.g3278 ⟨trivial, trivial, trivial, trivial, a3277, trivial⟩

theorem a3279 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0081.g3279 ⟨a3278, trivial, trivial, trivial, trivial⟩

theorem a3280 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3280 ⟨trivial, a3279, trivial⟩

theorem a3281 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0082.g3281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3282 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0082.g3282 ⟨a3281, trivial, trivial, trivial, trivial, trivial⟩

theorem a3283 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0082.g3283 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3284 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3284 ⟨trivial, a3283, trivial⟩

theorem a3285 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0082.g3285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3286 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0082.g3286 ⟨trivial, trivial, trivial, trivial, a3285, trivial⟩

theorem a3287 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0082.g3287 ⟨a3286, a3284, trivial, trivial, a3282, trivial⟩

theorem a3288 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0082.g3288 ⟨a3287, a3280, trivial, trivial⟩

theorem a3289 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0082.g3289 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3290 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3290 ⟨trivial, a3289, trivial⟩

theorem a3291 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0082.g3291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3292 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0082.g3292 ⟨a3291, a3290, trivial, trivial⟩

theorem a3293 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3293 ⟨trivial, a3292, trivial⟩

theorem a3294 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0082.g3294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3295 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0082.g3295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3296 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3296 ⟨trivial, a3295, trivial⟩

theorem a3297 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0082.g3297 ⟨trivial, a3296, trivial, trivial, trivial, a3294, trivial⟩

theorem a3298 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0082.g3298 ⟨a3297, a3293, trivial, trivial, trivial⟩

theorem a3299 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0082.g3299 ⟨a3298, a3288, trivial⟩

theorem a3300 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0082.g3300 ⟨trivial, trivial, trivial, trivial⟩

theorem a3301 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3301 ⟨trivial, a3300, trivial⟩

theorem a3302 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0082.g3302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3303 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0082.g3303 ⟨a3302, a3301, trivial, trivial⟩

theorem a3304 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0082.g3304 ⟨a3303, a3299, trivial⟩

theorem a3305 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0082.g3305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3306 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0082.g3306 ⟨a3305, trivial, trivial⟩

theorem a3307 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3307 ⟨trivial, a3306, trivial⟩

theorem a3308 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0082.g3308 ⟨trivial, trivial, trivial, trivial⟩

theorem a3309 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3309 ⟨trivial, a3308, trivial⟩

theorem a3310 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0082.g3310 ⟨trivial, a3309, trivial, trivial, trivial, trivial⟩

theorem a3311 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0082.g3311 ⟨a3310, a3307, trivial, trivial⟩

theorem a3312 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0082.g3312 ⟨trivial, trivial, trivial, trivial⟩

theorem a3313 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3313 ⟨trivial, a3312, trivial⟩

theorem a3314 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0082.g3314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3315 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0082.g3315 ⟨a3314, a3313, trivial, trivial, trivial⟩

theorem a3316 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0082.g3316 ⟨a3315, a3311, trivial⟩

theorem a3317 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0082.g3317 ⟨trivial, trivial, trivial, trivial⟩

theorem a3318 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0082.g3318 ⟨a3317, a3316, trivial⟩

theorem a3319 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0082.g3319 ⟨trivial, a3318, trivial⟩

theorem a3320 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0083.g3320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3321 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0083.g3321 ⟨a3320, trivial, trivial, trivial, trivial⟩

theorem a3322 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0083.g3322 ⟨trivial, a3321, trivial⟩

theorem a3323 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0083.g3323 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3324 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0083.g3324 ⟨trivial, a3323, trivial⟩

theorem a3325 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0083.g3325 ⟨trivial, a3324, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3326 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0083.g3326 ⟨a3325, a3322, trivial, trivial, trivial⟩

theorem a3327 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0083.g3327 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3328 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0083.g3328 ⟨a3327, a3326, trivial⟩

theorem a3329 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0083.g3329 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3330 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0083.g3330 ⟨a3329, a3328, trivial⟩

theorem a3331 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0083.g3331 ⟨trivial, trivial, trivial, trivial⟩

theorem a3332 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0083.g3332 ⟨trivial, a3331, trivial⟩

theorem a3333 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0083.g3333 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3334 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0083.g3334 ⟨a3333, a3332, trivial, trivial, trivial⟩

theorem a3335 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0083.g3335 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3336 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0083.g3336 ⟨a3335, a3334, trivial⟩

theorem a3337 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0083.g3337 ⟨trivial, trivial, trivial⟩

theorem a3338 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0083.g3338 ⟨trivial, a3337, trivial⟩

theorem a3339 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0083.g3339 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3340 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0083.g3340 ⟨a3339, a3338, a3336, trivial⟩

theorem a3341 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0083.g3341 ⟨trivial, a3340, trivial⟩

theorem a3342 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0083.g3342 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3343 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0083.g3343 ⟨trivial, a3342, trivial⟩

theorem a3344 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0083.g3344 ⟨trivial, trivial, a3343, trivial⟩

theorem a3345 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0083.g3345 ⟨trivial, trivial, trivial, trivial⟩

theorem a3346 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0083.g3346 ⟨trivial, trivial, trivial, a3345, trivial⟩

theorem a3347 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0083.g3347 ⟨trivial, a3346, trivial⟩

theorem a3348 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0083.g3348 ⟨trivial, a3347, trivial, trivial, trivial, trivial, trivial, trivial, a3344, trivial⟩

theorem a3349 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0083.g3349 ⟨a3348, a3341, trivial, trivial, trivial, a3330, trivial⟩

theorem a3350 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0083.g3350 ⟨a3349, a3319, a3304, trivial⟩

theorem a3351 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0083.g3351 ⟨trivial, trivial, trivial, trivial⟩

theorem a3352 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0083.g3352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3353 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0083.g3353 ⟨a3352, trivial, a3351, trivial⟩

theorem a3354 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0083.g3354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3355 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0083.g3355 ⟨trivial, a3354, trivial⟩

theorem a3356 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0083.g3356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3357 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0083.g3357 ⟨a3356, a3355, trivial, trivial, trivial⟩

theorem a3358 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0083.g3358 ⟨a3357, a3353, trivial⟩

theorem a3359 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0083.g3359 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
