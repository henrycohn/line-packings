module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2260
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2261
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2262
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2263
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0564

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a90400 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90400 ⟨trivial, a90399, trivial⟩

theorem a90401 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2260.g90401 ⟨trivial, a90400, trivial, trivial⟩

theorem a90402 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90402 ⟨trivial, a90401, trivial⟩

theorem a90403 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90403 ⟨trivial, a90402, trivial⟩

theorem a90404 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90404 ⟨trivial, a90403, trivial⟩

theorem a90405 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2260.g90405 ⟨trivial, trivial, trivial⟩

theorem a90406 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2260.g90406 ⟨trivial, trivial, a90405, trivial⟩

theorem a90407 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90407 ⟨trivial, a90406, trivial⟩

theorem a90408 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2260.g90408 ⟨trivial, trivial, trivial, trivial⟩

theorem a90409 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2260.g90409 ⟨a90408, trivial⟩

theorem a90410 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2260.g90410 ⟨a90409, trivial⟩

theorem a90411 : GoodAt (mkPar 12 5) tab12 [5, 7, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90411 ⟨trivial, a90410, trivial⟩

theorem a90412 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2260.g90412 ⟨trivial, trivial, a90411, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90413 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2260.g90413 ⟨a90412, a90407, a90404, a90398, trivial, trivial, trivial, a90391, trivial⟩

theorem a90414 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2260.g90414 ⟨a90413, a90387, trivial, trivial, a90379, trivial⟩

theorem a90415 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2260.g90415 ⟨a90414, a90365, trivial⟩

theorem a90416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2260.g90416 ⟨trivial, trivial, trivial, trivial⟩

theorem a90417 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90417 ⟨trivial, a90416, trivial⟩

theorem a90418 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90418 ⟨trivial, a90417, trivial⟩

theorem a90419 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2260.g90419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90420 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2260.g90420 ⟨a90419, a90418, trivial⟩

theorem a90421 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90421 ⟨trivial, a90420, trivial⟩

theorem a90422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2260.g90422 ⟨a90421, a90415, trivial⟩

theorem a90423 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2260.g90423 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90424 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2260.g90424 ⟨trivial, trivial, a90423, trivial⟩

theorem a90425 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2260.g90425 ⟨trivial, trivial, trivial, trivial⟩

theorem a90426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90426 ⟨trivial, a90425, trivial⟩

theorem a90427 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2260.g90427 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90428 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2260.g90428 ⟨a90427, trivial, trivial, trivial, trivial⟩

theorem a90429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2260.g90429 ⟨a90428, a90426, a90424, trivial⟩

theorem a90430 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2260.g90430 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2260.g90431 ⟨a90430, a90429, trivial⟩

theorem a90432 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2260.g90432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90433 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2260.g90433 ⟨a90432, trivial, trivial, trivial, trivial⟩

theorem a90434 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2260.g90434 ⟨a90433, a90431, trivial⟩

theorem a90435 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2260.g90435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90436 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90436 ⟨trivial, a90435, trivial⟩

theorem a90437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2260.g90437 ⟨trivial, trivial, a90436, trivial⟩

theorem a90438 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2260.g90438 ⟨trivial, trivial, trivial⟩

theorem a90439 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2260.g90439 ⟨trivial, a90438, trivial⟩

theorem a90440 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2261.g90440 ⟨trivial, a90439, trivial⟩

theorem a90441 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2261.g90441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90442 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2261.g90442 ⟨a90441, a90440, trivial, trivial, trivial, a90437, trivial⟩

theorem a90443 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2261.g90443 ⟨a90442, a90434, trivial⟩

theorem a90444 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2261.g90444 ⟨trivial, trivial, trivial⟩

theorem a90445 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2261.g90445 ⟨trivial, trivial, a90444, trivial⟩

theorem a90446 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2261.g90446 ⟨trivial, trivial, trivial⟩

theorem a90447 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2261.g90447 ⟨trivial, a90446, trivial⟩

theorem a90448 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2261.g90448 ⟨trivial, a90447, a90445, trivial, trivial⟩

theorem a90449 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2261.g90449 ⟨trivial, trivial, trivial⟩

theorem a90450 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2261.g90450 ⟨trivial, trivial, a90449, trivial⟩

theorem a90451 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2261.g90451 ⟨trivial, trivial, trivial, trivial⟩

theorem a90452 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2261.g90452 ⟨trivial, trivial, trivial, trivial⟩

theorem a90453 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2261.g90453 ⟨trivial, a90452, trivial⟩

theorem a90454 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2261.g90454 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90455 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2261.g90455 ⟨a90454, a90453, a90451, trivial⟩

theorem a90456 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2261.g90456 ⟨trivial, trivial, trivial, trivial⟩

theorem a90457 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2261.g90457 ⟨trivial, trivial, a90456, trivial⟩

theorem a90458 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2261.g90458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90459 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2261.g90459 ⟨a90458, a90457, trivial, trivial, trivial⟩

theorem a90460 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2261.g90460 ⟨a90459, a90455, trivial⟩

theorem a90461 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2261.g90461 ⟨trivial, trivial, trivial⟩

theorem a90462 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2261.g90462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90463 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2261.g90463 ⟨a90462, trivial, trivial, trivial, a90461, trivial⟩

theorem a90464 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2261.g90464 ⟨a90463, a90460, trivial⟩

theorem a90465 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2261.g90465 ⟨trivial, trivial, trivial⟩

theorem a90466 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2261.g90466 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90467 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2261.g90467 ⟨a90466, a90465, trivial, trivial, trivial⟩

theorem a90468 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2261.g90468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90469 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2261.g90469 ⟨a90468, a90467, trivial⟩

theorem a90470 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2261.g90470 ⟨trivial, trivial, trivial, trivial⟩

theorem a90471 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2261.g90471 ⟨trivial, trivial, trivial, trivial, a90470, trivial⟩

theorem a90472 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2261.g90472 ⟨a90471, a90469, trivial⟩

theorem a90473 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2261.g90473 ⟨trivial, a90472, trivial⟩

theorem a90474 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2261.g90474 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90475 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2261.g90475 ⟨trivial, a90474, trivial⟩

theorem a90476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2261.g90476 ⟨trivial, trivial, trivial⟩

theorem a90477 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2261.g90477 ⟨trivial, a90476, trivial⟩

theorem a90478 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2261.g90478 ⟨trivial, a90477, a90475, trivial⟩

theorem a90479 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2261.g90479 ⟨trivial, trivial, trivial⟩

theorem a90480 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2262.g90480 ⟨trivial, trivial, a90479, trivial⟩

theorem a90481 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90481 ⟨trivial, a90480, trivial⟩

theorem a90482 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2262.g90482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90483 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2262.g90483 ⟨a90482, a90481, trivial, trivial, trivial, a90478, trivial⟩

theorem a90484 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2262.g90484 ⟨a90483, a90473, a90464, trivial⟩

theorem a90485 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2262.g90485 ⟨trivial, trivial, trivial, trivial⟩

theorem a90486 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90486 ⟨trivial, a90485, trivial⟩

theorem a90487 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2262.g90487 ⟨a90486, a90484, trivial⟩

theorem a90488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2262.g90488 ⟨trivial, trivial, trivial, trivial⟩

theorem a90489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90489 ⟨trivial, a90488, trivial⟩

theorem a90490 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90490 ⟨trivial, a90489, trivial⟩

theorem a90491 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2262.g90491 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90492 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90492 ⟨trivial, a90491, trivial⟩

theorem a90493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90493 ⟨trivial, a90492, trivial⟩

theorem a90494 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90494 ⟨trivial, a90493, trivial⟩

theorem a90495 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2262.g90495 ⟨trivial, a90494, a90490, trivial⟩

theorem a90496 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2262.g90496 ⟨trivial, trivial, trivial, trivial⟩

theorem a90497 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90497 ⟨trivial, a90496, trivial⟩

theorem a90498 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2262.g90498 ⟨trivial, a90497, trivial, trivial, trivial⟩

theorem a90499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2262.g90499 ⟨trivial, trivial, trivial⟩

theorem a90500 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2262.g90500 ⟨trivial, trivial, trivial⟩

theorem a90501 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90501 ⟨trivial, a90500, trivial⟩

theorem a90502 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2262.g90502 ⟨trivial, a90501, a90499, trivial⟩

theorem a90503 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2262.g90503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90504 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90504 ⟨trivial, a90503, trivial⟩

theorem a90505 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2262.g90505 ⟨trivial, trivial, a90504, trivial⟩

theorem a90506 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90506 ⟨trivial, a90505, trivial⟩

theorem a90507 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2262.g90507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90508 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2262.g90508 ⟨a90507, a90506, trivial, a90502, trivial⟩

theorem a90509 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90509 ⟨trivial, a90508, trivial⟩

theorem a90510 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2262.g90510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90511 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2262.g90511 ⟨a90510, a90509, trivial, a90498, trivial, trivial, trivial, a90495, trivial⟩

theorem a90512 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2262.g90512 ⟨a90511, a90487, a90450, a90448, trivial, trivial, a90443, trivial⟩

theorem a90513 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2262.g90513 ⟨a90512, a90422, a90282, trivial⟩

theorem a90514 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2262.g90514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2262.g90515 ⟨a90514, trivial, trivial⟩

theorem a90516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2262.g90516 ⟨trivial, trivial, trivial⟩

theorem a90517 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2262.g90517 ⟨trivial, a90516, trivial⟩

theorem a90518 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2262.g90518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90519 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2262.g90519 ⟨a90518, a90517, trivial⟩

theorem a90520 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2263.g90520 ⟨trivial, trivial, a90519, trivial⟩

theorem a90521 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2263.g90521 ⟨trivial, trivial, trivial⟩

theorem a90522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2263.g90522 ⟨a90521, trivial⟩

theorem a90523 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2263.g90523 ⟨trivial, a90522, trivial⟩

theorem a90524 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2263.g90524 ⟨trivial, a90523, trivial⟩

theorem a90525 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2263.g90525 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90526 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2263.g90526 ⟨a90525, a90524, trivial⟩

theorem a90527 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2263.g90527 ⟨trivial, a90526, trivial⟩

theorem a90528 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2263.g90528 ⟨trivial, a90527, a90520, a90515, trivial⟩

theorem a90529 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2263.g90529 ⟨trivial, trivial, trivial, trivial⟩

theorem a90530 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2263.g90530 ⟨a90529, trivial⟩

theorem a90531 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2263.g90531 ⟨trivial, a90530, trivial, trivial⟩

theorem a90532 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2263.g90532 ⟨trivial, a90531, trivial, trivial, trivial, trivial⟩

theorem a90533 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2263.g90533 ⟨a90532, trivial, trivial⟩

theorem a90534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2263.g90534 ⟨a90533, trivial, trivial⟩

theorem a90535 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2263.g90535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90536 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2263.g90536 ⟨a90535, a90534, trivial⟩

theorem a90537 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2263.g90537 ⟨trivial, trivial, trivial, trivial⟩

theorem a90538 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2263.g90538 ⟨trivial, trivial, trivial, trivial⟩

theorem a90539 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2263.g90539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90540 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2263.g90540 ⟨a90539, a90538, trivial, trivial, a90537, trivial⟩

theorem a90541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2263.g90541 ⟨a90540, a90536, trivial⟩

theorem a90542 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2263.g90542 ⟨trivial, trivial, trivial, trivial⟩

theorem a90543 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2263.g90543 ⟨a90542, trivial, a90541, trivial⟩

theorem a90544 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2263.g90544 ⟨trivial, trivial, trivial, trivial⟩

theorem a90545 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2263.g90545 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2263.g90546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90547 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2263.g90547 ⟨a90546, a90545, trivial⟩

theorem a90548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2263.g90548 ⟨a90547, trivial⟩

theorem a90549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2263.g90549 ⟨trivial, a90548, trivial⟩

theorem a90550 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2263.g90550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90551 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2263.g90551 ⟨a90550, a90549, a90544, trivial⟩

theorem a90552 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2263.g90552 ⟨a90551, trivial⟩

theorem a90553 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2263.g90553 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90554 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2263.g90554 ⟨a90553, trivial⟩

theorem a90555 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2263.g90555 ⟨trivial, trivial, trivial, trivial⟩

theorem a90556 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2263.g90556 ⟨a90555, trivial⟩

theorem a90557 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2263.g90557 ⟨trivial, a90556, a90554, trivial, trivial⟩

theorem a90558 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2263.g90558 ⟨trivial, trivial, a90557, trivial, trivial, trivial, trivial⟩

theorem a90559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2263.g90559 ⟨a90558, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
