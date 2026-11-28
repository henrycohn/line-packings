module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0080
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0081
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0082
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0083
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0019

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a3200 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0080.g3200 ⟨a3199, trivial, trivial⟩

theorem a3201 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0080.g3201 ⟨a3200, a3198, trivial⟩

theorem a3202 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0080.g3202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3203 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0080.g3203 ⟨a3202, trivial, trivial, trivial, trivial, trivial⟩

theorem a3204 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0080.g3204 ⟨a3203, a3201, trivial⟩

theorem a3205 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0080.g3205 ⟨trivial, trivial, trivial, trivial⟩

theorem a3206 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0080.g3206 ⟨a3205, trivial⟩

theorem a3207 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3207 ⟨trivial, a3206, trivial⟩

theorem a3208 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3208 ⟨trivial, a3207, trivial⟩

theorem a3209 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0080.g3209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3210 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0080.g3210 ⟨a3209, a3208, trivial, trivial⟩

theorem a3211 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0080.g3211 ⟨a3210, trivial, trivial⟩

theorem a3212 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0080.g3212 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3213 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0080.g3213 ⟨a3212, a3211, trivial⟩

theorem a3214 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0080.g3214 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3215 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0080.g3215 ⟨a3214, a3213, trivial⟩

theorem a3216 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3216 ⟨trivial, a3215, trivial⟩

theorem a3217 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0080.g3217 ⟨trivial, trivial, trivial, trivial⟩

theorem a3218 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0080.g3218 ⟨trivial, trivial, trivial⟩

theorem a3219 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0080.g3219 ⟨trivial, trivial, a3218, trivial⟩

theorem a3220 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3220 ⟨trivial, a3219, trivial⟩

theorem a3221 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0080.g3221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3222 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0080.g3222 ⟨a3221, a3220, trivial, trivial, trivial, a3217, trivial⟩

theorem a3223 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0080.g3223 ⟨a3222, a3216, a3204, trivial⟩

theorem a3224 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3224 ⟨trivial, a3223, trivial⟩

theorem a3225 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0080.g3225 ⟨trivial, trivial, trivial⟩

theorem a3226 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0080.g3226 ⟨trivial, trivial, trivial⟩

theorem a3227 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3227 ⟨trivial, a3226, trivial⟩

theorem a3228 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0080.g3228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3229 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0080.g3229 ⟨a3228, a3227, a3225, trivial⟩

theorem a3230 : GoodAt (mkPar 11 5) tab11 [4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0080.g3230 ⟨trivial, trivial, trivial, trivial⟩

theorem a3231 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0080.g3231 ⟨trivial, trivial, trivial⟩

theorem a3232 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3232 ⟨trivial, a3231, trivial⟩

theorem a3233 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0080.g3233 ⟨trivial, a3232, trivial, trivial⟩

theorem a3234 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0080.g3234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3235 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0080.g3235 ⟨a3234, trivial, trivial⟩

theorem a3236 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3236 ⟨trivial, a3235, trivial⟩

theorem a3237 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0080.g3237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3238 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0080.g3238 ⟨a3237, trivial, a3236, trivial⟩

theorem a3239 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0080.g3239 ⟨trivial, a3238, trivial⟩

theorem a3240 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0081.g3240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3241 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0081.g3241 ⟨trivial, a3240, trivial⟩

theorem a3242 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block0081.g3242 ⟨trivial, a3241, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3243 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0081.g3243 ⟨a3242, a3239, trivial, a3233, trivial⟩

theorem a3244 : GoodAt (mkPar 11 5) tab11 [5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0081.g3244 ⟨trivial, a3243, trivial⟩

theorem a3245 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0081.g3245 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3246 : GoodAt (mkPar 11 5) tab11 [6, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0081.g3246 ⟨trivial, a3245, trivial⟩

theorem a3247 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block0081.g3247 ⟨trivial, a3246, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3248 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0081.g3248 ⟨a3247, a3244, a3230, trivial, trivial, trivial, a3229, trivial⟩

theorem a3249 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0081.g3249 ⟨a3248, a3224, a3191, trivial, trivial, a3188, trivial⟩

theorem a3250 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0081.g3250 ⟨a3249, a3167, a3072, trivial⟩

theorem a3251 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0081.g3251 ⟨trivial, trivial, trivial⟩

theorem a3252 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0081.g3252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3253 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0081.g3253 ⟨a3252, trivial, trivial, trivial, trivial⟩

theorem a3254 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0081.g3254 ⟨a3253, a3251, trivial⟩

theorem a3255 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0081.g3255 ⟨trivial, trivial, trivial, trivial⟩

theorem a3256 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0081.g3256 ⟨trivial, trivial, trivial⟩

theorem a3257 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0081.g3257 ⟨a3256, trivial⟩

theorem a3258 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0081.g3258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3259 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0081.g3259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3260 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block0081.g3260 ⟨a3259, trivial, trivial, trivial, trivial, trivial, a3258, trivial⟩

theorem a3261 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0081.g3261 ⟨a3260, a3257, trivial, trivial, a3255, trivial⟩

theorem a3262 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0081.g3262 ⟨a3261, a3254, trivial⟩

theorem a3263 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0081.g3263 ⟨trivial, trivial, trivial⟩

theorem a3264 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0081.g3264 ⟨a3263, trivial⟩

theorem a3265 : GoodAt (mkPar 11 5) tab11 [0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0081.g3265 ⟨trivial, trivial, trivial⟩

theorem a3266 : GoodAt (mkPar 11 5) tab11 [1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0081.g3266 ⟨trivial, a3265, trivial⟩

theorem a3267 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0081.g3267 ⟨trivial, a3266, trivial, trivial⟩

theorem a3268 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0081.g3268 ⟨a3267, a3264, a3262, trivial⟩

theorem a3269 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0081.g3269 ⟨trivial, trivial, trivial, trivial⟩

theorem a3270 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0081.g3270 ⟨trivial, a3269, trivial⟩

theorem a3271 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0081.g3271 ⟨a3270, trivial⟩

theorem a3272 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0081.g3272 ⟨trivial, trivial, trivial, trivial⟩

theorem a3273 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0081.g3273 ⟨trivial, a3272, trivial⟩

theorem a3274 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0081.g3274 ⟨a3273, trivial⟩

theorem a3275 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0081.g3275 ⟨a3274, a3271, trivial⟩

theorem a3276 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0081.g3276 ⟨a3275, trivial⟩

theorem a3277 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0081.g3277 ⟨a3276, trivial⟩

theorem a3278 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0081.g3278 ⟨trivial, trivial, trivial, trivial⟩

theorem a3279 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0081.g3279 ⟨a3278, trivial⟩

theorem a3280 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0082.g3280 ⟨trivial, a3279, trivial, trivial, trivial, trivial⟩

theorem a3281 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0082.g3281 ⟨a3280, trivial, trivial, trivial, trivial⟩

theorem a3282 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0082.g3282 ⟨a3281, trivial, trivial⟩

theorem a3283 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0082.g3283 ⟨a3282, a3277, trivial⟩

theorem a3284 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0082.g3284 ⟨trivial, trivial, trivial, trivial⟩

theorem a3285 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0082.g3285 ⟨a3284, trivial⟩

theorem a3286 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0082.g3286 ⟨trivial, a3285, trivial, trivial, trivial⟩

theorem a3287 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0082.g3287 ⟨a3286, trivial, trivial⟩

theorem a3288 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0082.g3288 ⟨a3287, trivial⟩

theorem a3289 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0082.g3289 ⟨trivial, a3288, trivial⟩

theorem a3290 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0082.g3290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3291 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0082.g3291 ⟨a3290, trivial, trivial, trivial, trivial⟩

theorem a3292 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0082.g3292 ⟨a3291, a3289, trivial⟩

theorem a3293 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0082.g3293 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3294 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0082.g3294 ⟨a3293, a3292, trivial⟩

theorem a3295 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0082.g3295 ⟨trivial, trivial, trivial⟩

theorem a3296 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0082.g3296 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3297 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0082.g3297 ⟨a3296, a3295, trivial⟩

theorem a3298 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0082.g3298 ⟨trivial, a3297, trivial⟩

theorem a3299 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0082.g3299 ⟨trivial, trivial, trivial, trivial⟩

theorem a3300 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0082.g3300 ⟨trivial, trivial, trivial, trivial⟩

theorem a3301 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0082.g3301 ⟨trivial, a3300, trivial⟩

theorem a3302 : GoodAt (mkPar 11 5) tab11 [1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0082.g3302 ⟨trivial, a3301, trivial⟩

theorem a3303 : GoodAt (mkPar 11 5) tab11 [3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0082.g3303 ⟨trivial, a3302, trivial, trivial⟩

theorem a3304 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0082.g3304 ⟨trivial, trivial, trivial, trivial⟩

theorem a3305 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0082.g3305 ⟨trivial, a3304, trivial⟩

theorem a3306 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0082.g3306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3307 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0082.g3307 ⟨trivial, a3306, trivial⟩

theorem a3308 : GoodAt (mkPar 11 5) tab11 [0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0082.g3308 ⟨trivial, a3307, trivial, trivial⟩

theorem a3309 : GoodAt (mkPar 11 5) tab11 [1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0082.g3309 ⟨a3308, trivial⟩

theorem a3310 : GoodAt (mkPar 11 5) tab11 [4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0082.g3310 ⟨trivial, a3309, trivial, trivial⟩

theorem a3311 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block0082.g3311 ⟨trivial, trivial, a3310, trivial, trivial, trivial, trivial, trivial⟩

theorem a3312 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0082.g3312 ⟨a3311, a3305, a3303, trivial, trivial, a3299, trivial⟩

theorem a3313 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0082.g3313 ⟨a3312, a3298, trivial, trivial, a3294, trivial⟩

theorem a3314 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0082.g3314 ⟨a3313, a3283, trivial⟩

theorem a3315 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0082.g3315 ⟨trivial, trivial, trivial, trivial⟩

theorem a3316 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0082.g3316 ⟨trivial, a3315, trivial⟩

theorem a3317 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0082.g3317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3318 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0082.g3318 ⟨a3317, a3316, trivial, trivial⟩

theorem a3319 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0082.g3319 ⟨a3318, trivial⟩

theorem a3320 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0083.g3320 ⟨trivial, a3319, trivial⟩

theorem a3321 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0083.g3321 ⟨trivial, a3320, trivial, trivial, trivial⟩

theorem a3322 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0083.g3322 ⟨a3321, trivial, trivial⟩

theorem a3323 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0083.g3323 ⟨a3322, trivial, trivial⟩

theorem a3324 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0083.g3324 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3325 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0083.g3325 ⟨a3324, trivial, trivial, trivial, trivial⟩

theorem a3326 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0083.g3326 ⟨a3325, a3323, trivial⟩

theorem a3327 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0083.g3327 ⟨trivial, trivial, trivial⟩

theorem a3328 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0083.g3328 ⟨trivial, trivial, a3327, trivial⟩

theorem a3329 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0083.g3329 ⟨trivial, trivial, trivial⟩

theorem a3330 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0083.g3330 ⟨a3329, trivial⟩

theorem a3331 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0083.g3331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3332 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0083.g3332 ⟨trivial, trivial, trivial⟩

theorem a3333 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0083.g3333 ⟨trivial, a3332, trivial⟩

theorem a3334 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0083.g3334 ⟨trivial, a3333, trivial⟩

theorem a3335 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0083.g3335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3336 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block0083.g3336 ⟨a3335, trivial, a3334, trivial, trivial, trivial, a3331, trivial⟩

theorem a3337 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0083.g3337 ⟨a3336, a3330, trivial, trivial, a3328, trivial⟩

theorem a3338 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0083.g3338 ⟨a3337, a3326, trivial⟩

theorem a3339 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0083.g3339 ⟨trivial, trivial, trivial⟩

theorem a3340 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0083.g3340 ⟨a3339, a3338, trivial⟩

theorem a3341 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0083.g3341 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3342 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0083.g3342 ⟨a3341, trivial, trivial⟩

theorem a3343 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0083.g3343 ⟨a3342, trivial, trivial⟩

theorem a3344 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0083.g3344 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3345 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0083.g3345 ⟨a3344, a3343, trivial⟩

theorem a3346 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0083.g3346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3347 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0083.g3347 ⟨a3346, trivial, trivial⟩

theorem a3348 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0083.g3348 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3349 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0083.g3349 ⟨a3348, a3347, trivial⟩

theorem a3350 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0083.g3350 ⟨trivial, a3349, trivial⟩

theorem a3351 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0083.g3351 ⟨trivial, trivial, trivial, trivial⟩

theorem a3352 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0083.g3352 ⟨trivial, a3351, trivial⟩

theorem a3353 : GoodAt (mkPar 11 5) tab11 [6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0083.g3353 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3354 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block0083.g3354 ⟨a3353, a3352, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3355 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0083.g3355 ⟨a3354, a3350, a3345, trivial⟩

theorem a3356 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0083.g3356 ⟨trivial, trivial, trivial⟩

theorem a3357 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0083.g3357 ⟨trivial, a3356, trivial, trivial, trivial, trivial⟩

theorem a3358 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0083.g3358 ⟨a3357, trivial, trivial⟩

theorem a3359 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0083.g3359 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
