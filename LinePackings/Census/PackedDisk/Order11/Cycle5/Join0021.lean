module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0084
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0085
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0086
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0087
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0020

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a3360 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3360 ⟨trivial, a3359, trivial⟩

theorem a3361 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0084.g3361 ⟨trivial, trivial, trivial⟩

theorem a3362 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3362 ⟨trivial, a3361, trivial⟩

theorem a3363 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0084.g3363 ⟨trivial, a3362, trivial, trivial, trivial, trivial⟩

theorem a3364 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0084.g3364 ⟨a3363, a3360, trivial⟩

theorem a3365 : GoodAt (mkPar 11 5) tab11 [1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3365 ⟨trivial, a3364, trivial⟩

theorem a3366 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0084.g3366 ⟨trivial, a3365, a3358, trivial⟩

theorem a3367 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0084.g3367 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3368 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0084.g3368 ⟨a3367, trivial, trivial⟩

theorem a3369 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0084.g3369 ⟨a3368, trivial, trivial⟩

theorem a3370 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0084.g3370 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3371 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0084.g3371 ⟨a3370, a3369, trivial⟩

theorem a3372 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0084.g3372 ⟨trivial, trivial, trivial⟩

theorem a3373 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3373 ⟨trivial, a3372, trivial⟩

theorem a3374 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3374 ⟨trivial, a3373, trivial⟩

theorem a3375 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0084.g3375 ⟨trivial, trivial, trivial, trivial⟩

theorem a3376 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3376 ⟨trivial, a3375, trivial⟩

theorem a3377 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0084.g3377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3378 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block0084.g3378 ⟨a3377, a3376, trivial, trivial, trivial, trivial, trivial⟩

theorem a3379 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0084.g3379 ⟨a3378, a3374, a3371, trivial⟩

theorem a3380 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3380 ⟨trivial, a3379, trivial⟩

theorem a3381 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0084.g3381 ⟨trivial, trivial, trivial, trivial⟩

theorem a3382 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0084.g3382 ⟨trivial, trivial, trivial, trivial⟩

theorem a3383 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3383 ⟨trivial, a3382, trivial⟩

theorem a3384 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0084.g3384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3385 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0084.g3385 ⟨a3384, a3383, trivial, a3381, trivial⟩

theorem a3386 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0084.g3386 ⟨trivial, trivial, trivial, trivial⟩

theorem a3387 : GoodAt (mkPar 11 5) tab11 [0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0084.g3387 ⟨trivial, trivial, trivial, trivial⟩

theorem a3388 : GoodAt (mkPar 11 5) tab11 [1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3388 ⟨trivial, a3387, trivial⟩

theorem a3389 : GoodAt (mkPar 11 5) tab11 [5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0084.g3389 ⟨trivial, a3388, a3386, trivial⟩

theorem a3390 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0084.g3390 ⟨trivial, trivial, trivial, trivial⟩

theorem a3391 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0084.g3391 ⟨trivial, trivial, trivial⟩

theorem a3392 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0084.g3392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3393 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0084.g3393 ⟨a3392, a3391, trivial, a3390, trivial⟩

theorem a3394 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3394 ⟨trivial, a3393, trivial⟩

theorem a3395 : GoodAt (mkPar 11 5) tab11 [0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0084.g3395 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3396 : GoodAt (mkPar 11 5) tab11 [1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0084.g3396 ⟨trivial, a3395, trivial⟩

theorem a3397 : GoodAt (mkPar 11 5) tab11 [6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0084.g3397 ⟨trivial, a3396, trivial, trivial⟩

theorem a3398 : GoodAt (mkPar 11 5) tab11 [8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0084.g3398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3399 : GoodAt (mkPar 11 5) tab11 [7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 191 Block0084.g3399 ⟨a3398, trivial, a3397, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3400 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block0085.g3400 ⟨a3399, a3394, a3389, trivial, trivial, trivial, trivial, a3385, trivial⟩

theorem a3401 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0085.g3401 ⟨a3400, a3380, a3366, trivial, trivial, a3355, trivial⟩

theorem a3402 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0085.g3402 ⟨a3401, a3340, a3314, trivial⟩

theorem a3403 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0085.g3403 ⟨trivial, trivial, trivial⟩

theorem a3404 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0085.g3404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3405 : GoodAt (mkPar 11 5) tab11 [0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0085.g3405 ⟨a3404, trivial, a3403, trivial⟩

theorem a3406 : GoodAt (mkPar 11 5) tab11 [1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3406 ⟨trivial, a3405, trivial⟩

theorem a3407 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0085.g3407 ⟨a3406, a3402, trivial⟩

theorem a3408 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0085.g3408 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3409 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0085.g3409 ⟨a3408, trivial, trivial⟩

theorem a3410 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0085.g3410 ⟨a3409, trivial, trivial⟩

theorem a3411 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0085.g3411 ⟨trivial, trivial, trivial⟩

theorem a3412 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3412 ⟨trivial, a3411, trivial⟩

theorem a3413 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3413 ⟨trivial, a3412, trivial⟩

theorem a3414 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3414 ⟨trivial, a3413, trivial⟩

theorem a3415 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3415 ⟨trivial, a3414, trivial⟩

theorem a3416 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0085.g3416 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3417 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0085.g3417 ⟨trivial, trivial, trivial⟩

theorem a3418 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3418 ⟨trivial, a3417, trivial⟩

theorem a3419 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3419 ⟨trivial, a3418, trivial⟩

theorem a3420 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3420 ⟨trivial, a3419, trivial⟩

theorem a3421 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3421 ⟨trivial, a3420, trivial⟩

theorem a3422 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0085.g3422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3423 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0085.g3423 ⟨a3422, a3421, a3416, trivial, trivial, a3415, trivial⟩

theorem a3424 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0085.g3424 ⟨a3423, a3410, trivial⟩

theorem a3425 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0085.g3425 ⟨trivial, trivial, trivial⟩

theorem a3426 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0085.g3426 ⟨trivial, trivial, trivial⟩

theorem a3427 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0085.g3427 ⟨a3426, trivial⟩

theorem a3428 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3428 ⟨trivial, a3427, trivial⟩

theorem a3429 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3429 ⟨trivial, a3428, trivial⟩

theorem a3430 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0085.g3430 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3431 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0085.g3431 ⟨a3430, a3429, trivial⟩

theorem a3432 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3432 ⟨trivial, a3431, trivial⟩

theorem a3433 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0085.g3433 ⟨trivial, a3432, trivial, a3425, trivial⟩

theorem a3434 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0085.g3434 ⟨trivial, trivial, trivial⟩

theorem a3435 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0085.g3435 ⟨a3434, trivial⟩

theorem a3436 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0085.g3436 ⟨trivial, a3435, trivial⟩

theorem a3437 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0085.g3437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3438 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0085.g3438 ⟨a3437, a3436, trivial⟩

theorem a3439 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0085.g3439 ⟨trivial, trivial, trivial, trivial⟩

theorem a3440 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0086.g3440 ⟨trivial, trivial, trivial⟩

theorem a3441 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0086.g3441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3442 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0086.g3442 ⟨a3441, a3440, trivial, trivial, trivial, a3439, trivial⟩

theorem a3443 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0086.g3443 ⟨a3442, a3438, trivial⟩

theorem a3444 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0086.g3444 ⟨trivial, a3443, trivial⟩

theorem a3445 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0086.g3445 ⟨trivial, trivial, trivial⟩

theorem a3446 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0086.g3446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3447 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0086.g3447 ⟨a3446, a3445, trivial, trivial⟩

theorem a3448 : GoodAt (mkPar 11 5) tab11 [3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0086.g3448 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3449 : GoodAt (mkPar 11 5) tab11 [4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0086.g3449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3450 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0086.g3450 ⟨trivial, trivial, trivial⟩

theorem a3451 : GoodAt (mkPar 11 5) tab11 [1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0086.g3451 ⟨trivial, a3450, trivial⟩

theorem a3452 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0086.g3452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3453 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0086.g3453 ⟨a3452, a3451, trivial, trivial⟩

theorem a3454 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0086.g3454 ⟨trivial, a3453, trivial⟩

theorem a3455 : GoodAt (mkPar 11 5) tab11 [0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0086.g3455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3456 : GoodAt (mkPar 11 5) tab11 [7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1022 Block0086.g3456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a3455, trivial⟩

theorem a3457 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block0086.g3457 ⟨a3456, a3454, trivial, a3449, a3448, trivial, trivial, a3447, trivial⟩

theorem a3458 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0086.g3458 ⟨a3457, a3444, a3433, a3424, trivial⟩

theorem a3459 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0086.g3459 ⟨trivial, trivial, trivial, trivial⟩

theorem a3460 : GoodAt (mkPar 11 5) tab11 [3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0086.g3460 ⟨trivial, trivial, a3459, trivial⟩

theorem a3461 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0086.g3461 ⟨trivial, trivial, trivial⟩

theorem a3462 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0086.g3462 ⟨trivial, trivial, trivial⟩

theorem a3463 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0086.g3463 ⟨trivial, a3462, trivial⟩

theorem a3464 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0086.g3464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3465 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0086.g3465 ⟨a3464, a3463, a3461, trivial⟩

theorem a3466 : GoodAt (mkPar 11 5) tab11 [4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0086.g3466 ⟨trivial, trivial, a3465, trivial⟩

theorem a3467 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0086.g3467 ⟨trivial, trivial, trivial, trivial⟩

theorem a3468 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0086.g3468 ⟨a3467, trivial⟩

theorem a3469 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0086.g3469 ⟨a3468, trivial⟩

theorem a3470 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0086.g3470 ⟨trivial, trivial, trivial⟩

theorem a3471 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0086.g3471 ⟨trivial, a3470, trivial⟩

theorem a3472 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0086.g3472 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3473 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0086.g3473 ⟨a3472, a3471, trivial, trivial⟩

theorem a3474 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0086.g3474 ⟨a3473, a3469, trivial⟩

theorem a3475 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0086.g3475 ⟨trivial, trivial, trivial⟩

theorem a3476 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0086.g3476 ⟨a3475, trivial⟩

theorem a3477 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0086.g3477 ⟨trivial, a3476, trivial⟩

theorem a3478 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0086.g3478 ⟨trivial, a3477, trivial⟩

theorem a3479 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0086.g3479 ⟨trivial, trivial, trivial⟩

theorem a3480 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0087.g3480 ⟨a3479, trivial⟩

theorem a3481 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3481 ⟨trivial, a3480, trivial⟩

theorem a3482 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0087.g3482 ⟨trivial, a3481, trivial, trivial⟩

theorem a3483 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0087.g3483 ⟨a3482, a3478, trivial⟩

theorem a3484 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0087.g3484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3485 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0087.g3485 ⟨a3484, trivial⟩

theorem a3486 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3486 ⟨trivial, a3485, trivial⟩

theorem a3487 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3487 ⟨trivial, a3486, trivial⟩

theorem a3488 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0087.g3488 ⟨trivial, a3487, trivial, trivial⟩

theorem a3489 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0087.g3489 ⟨a3488, a3483, trivial⟩

theorem a3490 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0087.g3490 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3491 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0087.g3491 ⟨a3490, trivial, trivial, trivial, trivial⟩

theorem a3492 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0087.g3492 ⟨a3491, a3489, trivial⟩

theorem a3493 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0087.g3493 ⟨trivial, trivial, trivial, trivial⟩

theorem a3494 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0087.g3494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3495 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0087.g3495 ⟨a3494, trivial, trivial, trivial, a3493, trivial⟩

theorem a3496 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0087.g3496 ⟨a3495, a3492, trivial⟩

theorem a3497 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3497 ⟨trivial, a3496, trivial⟩

theorem a3498 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0087.g3498 ⟨trivial, trivial, trivial⟩

theorem a3499 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3499 ⟨trivial, a3498, trivial⟩

theorem a3500 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3500 ⟨trivial, a3499, trivial⟩

theorem a3501 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0087.g3501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3502 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0087.g3502 ⟨a3501, a3500, trivial⟩

theorem a3503 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0087.g3503 ⟨trivial, trivial, trivial⟩

theorem a3504 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3504 ⟨trivial, a3503, trivial⟩

theorem a3505 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0087.g3505 ⟨trivial, trivial, trivial⟩

theorem a3506 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3506 ⟨trivial, a3505, trivial⟩

theorem a3507 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3507 ⟨trivial, a3506, trivial⟩

theorem a3508 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0087.g3508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3509 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0087.g3509 ⟨a3508, a3507, a3504, trivial⟩

theorem a3510 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3510 ⟨trivial, a3509, trivial⟩

theorem a3511 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0087.g3511 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3512 : GoodAt (mkPar 11 5) tab11 [5, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0087.g3512 ⟨trivial, a3511, trivial⟩

theorem a3513 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block0087.g3513 ⟨trivial, a3512, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3514 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0087.g3514 ⟨a3513, a3510, trivial, trivial, trivial, a3502, trivial⟩

theorem a3515 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0087.g3515 ⟨a3514, a3497, a3474, trivial⟩

theorem a3516 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0087.g3516 ⟨trivial, trivial, trivial⟩

theorem a3517 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0087.g3517 ⟨trivial, trivial, a3516, trivial⟩

theorem a3518 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0087.g3518 ⟨trivial, trivial, trivial⟩

theorem a3519 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0087.g3519 ⟨a3518, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
