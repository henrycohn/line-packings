module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2360
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2361
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2362
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2363
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0589

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a94400 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2360.g94400 ⟨trivial, trivial, trivial, trivial⟩

theorem a94401 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94401 ⟨trivial, a94400, trivial⟩

theorem a94402 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2360.g94402 ⟨trivial, a94401, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94403 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2360.g94403 ⟨a94402, a94399, trivial, trivial⟩

theorem a94404 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94404 ⟨trivial, a94403, trivial⟩

theorem a94405 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2360.g94405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94406 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2360.g94406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94407 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2360.g94407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94408 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94408 ⟨trivial, a94407, trivial⟩

theorem a94409 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 366 Block2360.g94409 ⟨trivial, a94408, trivial, trivial, a94406, trivial, trivial, trivial, a94405, trivial⟩

theorem a94410 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2360.g94410 ⟨a94409, a94404, trivial, a94393, trivial, trivial, a94387, trivial⟩

theorem a94411 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2360.g94411 ⟨a94410, a94376, a94335, trivial⟩

theorem a94412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2360.g94412 ⟨trivial, trivial, trivial, trivial⟩

theorem a94413 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2360.g94413 ⟨trivial, trivial, trivial⟩

theorem a94414 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2360.g94414 ⟨trivial, trivial, trivial⟩

theorem a94415 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94415 ⟨trivial, a94414, trivial⟩

theorem a94416 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2360.g94416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94417 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2360.g94417 ⟨a94416, a94415, a94413, trivial, trivial, a94412, trivial⟩

theorem a94418 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2360.g94418 ⟨a94417, trivial, trivial⟩

theorem a94419 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94419 ⟨trivial, a94418, trivial⟩

theorem a94420 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2360.g94420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2360.g94421 ⟨a94420, trivial, trivial⟩

theorem a94422 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2360.g94422 ⟨trivial, trivial, trivial, trivial⟩

theorem a94423 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94423 ⟨trivial, a94422, trivial⟩

theorem a94424 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2360.g94424 ⟨trivial, a94423, trivial, trivial, trivial, a94421, trivial⟩

theorem a94425 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2360.g94425 ⟨a94424, a94419, trivial, trivial⟩

theorem a94426 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2360.g94426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94427 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2360.g94427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94428 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94428 ⟨trivial, a94427, trivial⟩

theorem a94429 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2360.g94429 ⟨trivial, a94428, trivial, trivial, a94426, trivial⟩

theorem a94430 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2360.g94430 ⟨a94429, a94425, trivial⟩

theorem a94431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2360.g94431 ⟨trivial, trivial, trivial, trivial⟩

theorem a94432 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94432 ⟨trivial, a94431, trivial⟩

theorem a94433 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94433 ⟨trivial, a94432, trivial⟩

theorem a94434 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2360.g94434 ⟨a94433, trivial⟩

theorem a94435 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2360.g94435 ⟨trivial, trivial, trivial, trivial⟩

theorem a94436 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94436 ⟨trivial, a94435, trivial⟩

theorem a94437 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2360.g94437 ⟨trivial, trivial, trivial⟩

theorem a94438 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2360.g94438 ⟨trivial, a94437, trivial⟩

theorem a94439 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2360.g94439 ⟨trivial, a94438, a94436, trivial⟩

theorem a94440 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2361.g94440 ⟨a94439, a94434, a94430, trivial⟩

theorem a94441 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2361.g94441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94442 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2361.g94442 ⟨a94441, trivial, trivial, trivial⟩

theorem a94443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2361.g94443 ⟨trivial, trivial, a94442, trivial⟩

theorem a94444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2361.g94444 ⟨trivial, trivial, trivial, trivial⟩

theorem a94445 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2361.g94445 ⟨trivial, a94444, trivial⟩

theorem a94446 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2361.g94446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94447 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2361.g94447 ⟨trivial, trivial, a94446, trivial⟩

theorem a94448 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2361.g94448 ⟨trivial, trivial, trivial, trivial, trivial, a94447, trivial⟩

theorem a94449 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2361.g94449 ⟨a94448, a94445, a94443, trivial⟩

theorem a94450 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2361.g94450 ⟨trivial, trivial, trivial, trivial⟩

theorem a94451 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2361.g94451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94452 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2361.g94452 ⟨trivial, trivial, a94451, trivial⟩

theorem a94453 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2361.g94453 ⟨trivial, a94452, trivial⟩

theorem a94454 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2361.g94454 ⟨trivial, a94453, trivial, a94450, trivial⟩

theorem a94455 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2361.g94455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94456 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2361.g94456 ⟨trivial, a94455, trivial⟩

theorem a94457 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2361.g94457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94458 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2361.g94458 ⟨a94457, a94456, trivial, trivial, trivial, trivial, a94454, trivial⟩

theorem a94459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2361.g94459 ⟨a94458, trivial, a94449, trivial⟩

theorem a94460 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2361.g94460 ⟨trivial, trivial, trivial, trivial⟩

theorem a94461 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2361.g94461 ⟨trivial, a94460, trivial⟩

theorem a94462 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2361.g94462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94463 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2361.g94463 ⟨a94462, a94461, trivial, trivial⟩

theorem a94464 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2361.g94464 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94465 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2361.g94465 ⟨a94464, trivial, a94463, trivial⟩

theorem a94466 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2361.g94466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2361.g94467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94468 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2361.g94468 ⟨trivial, trivial, trivial, trivial, trivial, a94467, trivial⟩

theorem a94469 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2361.g94469 ⟨a94468, a94466, trivial⟩

theorem a94470 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2361.g94470 ⟨trivial, a94469, trivial⟩

theorem a94471 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2361.g94471 ⟨trivial, a94470, trivial⟩

theorem a94472 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2361.g94472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94473 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2361.g94473 ⟨a94472, trivial, trivial⟩

theorem a94474 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2361.g94474 ⟨trivial, a94473, trivial⟩

theorem a94475 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2361.g94475 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94476 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2361.g94476 ⟨a94475, a94474, a94471, trivial⟩

theorem a94477 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2361.g94477 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94478 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2361.g94478 ⟨trivial, trivial, a94477, trivial⟩

theorem a94479 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2361.g94479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94480 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2362.g94480 ⟨a94479, trivial, a94478, trivial⟩

theorem a94481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2362.g94481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94482 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2362.g94482 ⟨trivial, trivial, trivial, trivial⟩

theorem a94483 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94483 ⟨trivial, a94482, trivial⟩

theorem a94484 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2362.g94484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94485 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2362.g94485 ⟨a94484, a94483, trivial, trivial, trivial, a94481, trivial⟩

theorem a94486 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2362.g94486 ⟨a94485, a94480, trivial⟩

theorem a94487 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94487 ⟨trivial, a94486, trivial⟩

theorem a94488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2362.g94488 ⟨trivial, trivial, trivial, trivial⟩

theorem a94489 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2362.g94489 ⟨trivial, trivial, trivial, trivial⟩

theorem a94490 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2362.g94490 ⟨trivial, trivial, trivial, trivial⟩

theorem a94491 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94491 ⟨trivial, a94490, trivial⟩

theorem a94492 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2362.g94492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94493 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2362.g94493 ⟨a94492, a94491, a94489, a94488, trivial⟩

theorem a94494 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2362.g94494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94495 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94495 ⟨trivial, a94494, trivial⟩

theorem a94496 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2362.g94496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94497 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2362.g94497 ⟨a94496, a94495, trivial, a94493, trivial⟩

theorem a94498 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2362.g94498 ⟨trivial, trivial, trivial, trivial⟩

theorem a94499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2362.g94499 ⟨trivial, trivial, trivial, trivial⟩

theorem a94500 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94500 ⟨trivial, a94499, trivial⟩

theorem a94501 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94501 ⟨trivial, a94500, trivial⟩

theorem a94502 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2362.g94502 ⟨trivial, trivial, a94501, trivial⟩

theorem a94503 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2362.g94503 ⟨trivial, trivial, trivial⟩

theorem a94504 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94504 ⟨trivial, a94503, trivial⟩

theorem a94505 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94505 ⟨trivial, a94504, trivial⟩

theorem a94506 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2362.g94506 ⟨trivial, trivial, trivial, trivial⟩

theorem a94507 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2362.g94507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94508 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2362.g94508 ⟨a94507, trivial, a94506, trivial⟩

theorem a94509 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94509 ⟨trivial, a94508, trivial⟩

theorem a94510 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2362.g94510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94511 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2362.g94511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a94510, trivial⟩

theorem a94512 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 14 Block2362.g94512 ⟨a94511, a94509, a94505, a94502, a94498, trivial, trivial, trivial, a94497, trivial⟩

theorem a94513 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2362.g94513 ⟨a94512, a94487, a94476, a94465, trivial, trivial, a94459, trivial⟩

theorem a94514 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2362.g94514 ⟨a94513, trivial, trivial⟩

theorem a94515 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2362.g94515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94516 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2362.g94516 ⟨a94515, trivial, trivial⟩

theorem a94517 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2362.g94517 ⟨trivial, a94516, trivial⟩

theorem a94518 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2362.g94518 ⟨a94517, a94514, trivial⟩

theorem a94519 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2362.g94519 ⟨trivial, trivial, trivial, trivial⟩

theorem a94520 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2363.g94520 ⟨trivial, trivial, a94519, trivial⟩

theorem a94521 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2363.g94521 ⟨trivial, trivial, trivial, trivial⟩

theorem a94522 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2363.g94522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94523 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2363.g94523 ⟨trivial, trivial, trivial, trivial⟩

theorem a94524 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2363.g94524 ⟨trivial, a94523, trivial⟩

theorem a94525 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2363.g94525 ⟨trivial, a94524, trivial⟩

theorem a94526 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2363.g94526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94527 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2363.g94527 ⟨a94526, a94525, trivial, a94522, a94521, trivial, trivial, a94520, trivial⟩

theorem a94528 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2363.g94528 ⟨a94527, trivial, trivial⟩

theorem a94529 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2363.g94529 ⟨trivial, trivial, trivial⟩

theorem a94530 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2363.g94530 ⟨trivial, a94529, trivial⟩

theorem a94531 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2363.g94531 ⟨trivial, a94530, trivial, trivial⟩

theorem a94532 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2363.g94532 ⟨trivial, trivial, a94531, trivial⟩

theorem a94533 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2363.g94533 ⟨trivial, trivial, trivial⟩

theorem a94534 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2363.g94534 ⟨trivial, a94533, trivial⟩

theorem a94535 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2363.g94535 ⟨trivial, a94534, trivial, trivial⟩

theorem a94536 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2363.g94536 ⟨trivial, a94535, trivial⟩

theorem a94537 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2363.g94537 ⟨trivial, a94536, a94532, trivial⟩

theorem a94538 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2363.g94538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94539 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2363.g94539 ⟨a94538, trivial, trivial⟩

theorem a94540 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2363.g94540 ⟨trivial, trivial, a94539, trivial⟩

theorem a94541 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2363.g94541 ⟨trivial, trivial, trivial, trivial⟩

theorem a94542 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2363.g94542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94543 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2363.g94543 ⟨a94542, trivial, a94541, trivial⟩

theorem a94544 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2363.g94544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94545 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2363.g94545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94546 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2363.g94546 ⟨a94545, trivial, trivial, trivial, trivial, a94544, trivial⟩

theorem a94547 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2363.g94547 ⟨a94546, a94543, trivial⟩

theorem a94548 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2363.g94548 ⟨trivial, a94547, trivial⟩

theorem a94549 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2363.g94549 ⟨trivial, trivial, trivial, trivial⟩

theorem a94550 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2363.g94550 ⟨trivial, trivial, a94549, trivial⟩

theorem a94551 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2363.g94551 ⟨trivial, trivial, trivial, trivial⟩

theorem a94552 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2363.g94552 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94553 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2363.g94553 ⟨trivial, trivial, trivial, trivial⟩

theorem a94554 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2363.g94554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94555 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2363.g94555 ⟨a94554, trivial, a94553, trivial⟩

theorem a94556 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2363.g94556 ⟨trivial, a94555, trivial⟩

theorem a94557 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2363.g94557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94558 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2363.g94558 ⟨a94557, a94556, trivial, a94552, a94551, trivial, trivial, a94550, trivial⟩

theorem a94559 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2363.g94559 ⟨a94558, a94548, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
