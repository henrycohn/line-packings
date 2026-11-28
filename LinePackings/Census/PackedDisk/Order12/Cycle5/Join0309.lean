module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1236
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1237
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1238
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1239
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0308

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a49440 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1236.g49440 ⟨a49439, a49428, trivial⟩

theorem a49441 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49441 ⟨trivial, a49440, trivial⟩

theorem a49442 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1236.g49442 ⟨trivial, trivial, trivial⟩

theorem a49443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1236.g49443 ⟨trivial, trivial, trivial⟩

theorem a49444 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1236.g49444 ⟨trivial, a49443, trivial, trivial⟩

theorem a49445 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49445 ⟨trivial, a49444, trivial⟩

theorem a49446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49446 ⟨trivial, a49445, trivial⟩

theorem a49447 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49447 ⟨trivial, a49446, trivial⟩

theorem a49448 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1236.g49448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49449 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1236.g49449 ⟨a49448, a49447, a49442, trivial⟩

theorem a49450 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1236.g49450 ⟨trivial, trivial, trivial⟩

theorem a49451 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49451 ⟨trivial, a49450, trivial⟩

theorem a49452 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49452 ⟨trivial, a49451, trivial⟩

theorem a49453 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1236.g49453 ⟨trivial, a49452, trivial, trivial⟩

theorem a49454 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49454 ⟨trivial, a49453, trivial⟩

theorem a49455 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1236.g49455 ⟨trivial, a49454, trivial, trivial, trivial⟩

theorem a49456 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1236.g49456 ⟨trivial, trivial, trivial⟩

theorem a49457 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49457 ⟨trivial, a49456, trivial⟩

theorem a49458 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1236.g49458 ⟨trivial, trivial, trivial⟩

theorem a49459 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1236.g49459 ⟨trivial, a49458, trivial, trivial, trivial, trivial⟩

theorem a49460 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1236.g49460 ⟨a49459, trivial, trivial, trivial⟩

theorem a49461 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1236.g49461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49462 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1236.g49462 ⟨a49461, a49460, trivial⟩

theorem a49463 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1236.g49463 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1236.g49464 ⟨a49463, a49462, trivial⟩

theorem a49465 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49465 ⟨trivial, a49464, trivial⟩

theorem a49466 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1236.g49466 ⟨trivial, trivial, trivial, trivial⟩

theorem a49467 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49467 ⟨trivial, a49466, trivial⟩

theorem a49468 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1236.g49468 ⟨trivial, a49467, trivial, trivial, trivial, trivial, trivial⟩

theorem a49469 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1236.g49469 ⟨a49468, a49465, a49457, trivial⟩

theorem a49470 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49470 ⟨trivial, a49469, trivial⟩

theorem a49471 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1236.g49471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49472 : GoodAt (mkPar 12 5) tab12 [3, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1236.g49472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49473 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1236.g49473 ⟨trivial, trivial, trivial, trivial⟩

theorem a49474 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49474 ⟨trivial, a49473, trivial⟩

theorem a49475 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1236.g49475 ⟨trivial, a49474, trivial, trivial, trivial⟩

theorem a49476 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1236.g49476 ⟨a49475, trivial⟩

theorem a49477 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1236.g49477 ⟨trivial, a49476, trivial, trivial, trivial⟩

theorem a49478 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1236.g49478 ⟨trivial, trivial, trivial, trivial⟩

theorem a49479 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1236.g49479 ⟨trivial, a49478, trivial⟩

theorem a49480 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1237.g49480 ⟨trivial, a49479, trivial, trivial, trivial⟩

theorem a49481 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1237.g49481 ⟨trivial, a49480, trivial⟩

theorem a49482 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 166 Block1237.g49482 ⟨trivial, a49481, trivial, a49477, a49472, trivial, trivial, a49471, trivial⟩

theorem a49483 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1237.g49483 ⟨a49482, a49470, trivial, a49455, trivial, trivial, a49449, trivial⟩

theorem a49484 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1237.g49484 ⟨a49483, a49441, trivial, trivial, a49414, trivial⟩

theorem a49485 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1237.g49485 ⟨a49484, a49392, trivial⟩

theorem a49486 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1237.g49486 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49487 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1237.g49487 ⟨trivial, a49486, trivial⟩

theorem a49488 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1237.g49488 ⟨trivial, a49487, trivial, trivial, trivial⟩

theorem a49489 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1237.g49489 ⟨trivial, trivial, a49488, trivial⟩

theorem a49490 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1237.g49490 ⟨a49489, trivial⟩

theorem a49491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1237.g49491 ⟨a49490, trivial, trivial, trivial⟩

theorem a49492 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1237.g49492 ⟨a49491, trivial, trivial⟩

theorem a49493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1237.g49493 ⟨a49492, trivial⟩

theorem a49494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1237.g49494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49495 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1237.g49495 ⟨trivial, a49494, trivial⟩

theorem a49496 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1237.g49496 ⟨trivial, a49495, trivial, trivial⟩

theorem a49497 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1237.g49497 ⟨a49496, trivial⟩

theorem a49498 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1237.g49498 ⟨trivial, a49497, trivial, trivial, trivial, trivial, trivial⟩

theorem a49499 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1237.g49499 ⟨a49498, trivial, trivial, trivial, trivial⟩

theorem a49500 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1237.g49500 ⟨a49499, trivial, trivial⟩

theorem a49501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1237.g49501 ⟨a49500, a49493, trivial⟩

theorem a49502 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1237.g49502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49503 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1237.g49503 ⟨a49502, trivial, trivial, trivial, trivial, trivial⟩

theorem a49504 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1237.g49504 ⟨a49503, trivial, trivial⟩

theorem a49505 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1237.g49505 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49506 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1237.g49506 ⟨a49505, a49504, trivial⟩

theorem a49507 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1237.g49507 ⟨trivial, trivial, trivial, trivial⟩

theorem a49508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1237.g49508 ⟨trivial, trivial, trivial⟩

theorem a49509 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1237.g49509 ⟨trivial, a49508, trivial⟩

theorem a49510 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1237.g49510 ⟨trivial, a49509, trivial, trivial⟩

theorem a49511 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1237.g49511 ⟨trivial, a49510, trivial⟩

theorem a49512 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1237.g49512 ⟨trivial, a49511, trivial⟩

theorem a49513 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1237.g49513 ⟨trivial, a49512, trivial, trivial⟩

theorem a49514 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1237.g49514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49515 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1237.g49515 ⟨a49514, trivial, trivial⟩

theorem a49516 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1237.g49516 ⟨trivial, a49515, trivial⟩

theorem a49517 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1237.g49517 ⟨trivial, a49516, trivial⟩

theorem a49518 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1237.g49518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49519 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1237.g49519 ⟨trivial, trivial, trivial, trivial⟩

theorem a49520 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1238.g49520 ⟨a49519, trivial⟩

theorem a49521 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1238.g49521 ⟨trivial, a49520, trivial, trivial⟩

theorem a49522 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1238.g49522 ⟨trivial, trivial, trivial, trivial⟩

theorem a49523 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1238.g49523 ⟨trivial, trivial, a49522, trivial⟩

theorem a49524 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1238.g49524 ⟨trivial, a49523, trivial⟩

theorem a49525 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 174 Block1238.g49525 ⟨trivial, a49524, trivial, a49521, trivial, trivial, trivial, a49518, trivial⟩

theorem a49526 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1238.g49526 ⟨a49525, a49517, a49513, trivial, trivial, a49507, trivial⟩

theorem a49527 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1238.g49527 ⟨a49526, trivial, trivial, a49506, trivial⟩

theorem a49528 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1238.g49528 ⟨a49527, a49501, trivial⟩

theorem a49529 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1238.g49529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49530 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1238.g49530 ⟨a49529, trivial, trivial, trivial⟩

theorem a49531 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1238.g49531 ⟨a49530, trivial, trivial⟩

theorem a49532 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1238.g49532 ⟨trivial, a49531, trivial⟩

theorem a49533 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1238.g49533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49534 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1238.g49534 ⟨a49533, trivial, trivial, trivial, trivial, trivial⟩

theorem a49535 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1238.g49535 ⟨a49534, trivial, trivial⟩

theorem a49536 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1238.g49536 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49537 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1238.g49537 ⟨a49536, a49535, trivial⟩

theorem a49538 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1238.g49538 ⟨trivial, a49537, trivial⟩

theorem a49539 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1238.g49539 ⟨trivial, trivial, trivial, trivial⟩

theorem a49540 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1238.g49540 ⟨trivial, trivial, trivial, trivial⟩

theorem a49541 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1238.g49541 ⟨trivial, a49540, trivial⟩

theorem a49542 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1238.g49542 ⟨trivial, trivial, trivial⟩

theorem a49543 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1238.g49543 ⟨trivial, a49542, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49544 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1238.g49544 ⟨a49543, a49541, trivial, trivial, trivial, a49539, trivial⟩

theorem a49545 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1238.g49545 ⟨a49544, a49538, a49532, trivial⟩

theorem a49546 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1238.g49546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49547 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1238.g49547 ⟨trivial, a49546, trivial⟩

theorem a49548 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1238.g49548 ⟨trivial, a49547, trivial, trivial, trivial, trivial, trivial⟩

theorem a49549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1238.g49549 ⟨a49548, trivial, trivial, trivial⟩

theorem a49550 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1238.g49550 ⟨a49549, trivial, trivial⟩

theorem a49551 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1238.g49551 ⟨trivial, a49550, trivial⟩

theorem a49552 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1238.g49552 ⟨trivial, trivial, trivial⟩

theorem a49553 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1238.g49553 ⟨trivial, a49552, trivial⟩

theorem a49554 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1238.g49554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49555 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1238.g49555 ⟨a49554, a49553, trivial, trivial, trivial, trivial⟩

theorem a49556 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1238.g49556 ⟨a49555, a49551, trivial⟩

theorem a49557 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1238.g49557 ⟨trivial, a49556, trivial⟩

theorem a49558 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1238.g49558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49559 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1238.g49559 ⟨a49558, trivial, trivial⟩

theorem a49560 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1239.g49560 ⟨trivial, trivial, a49559, trivial⟩

theorem a49561 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1239.g49561 ⟨trivial, a49560, trivial⟩

theorem a49562 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1239.g49562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49563 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1239.g49563 ⟨a49562, a49561, trivial, trivial, trivial⟩

theorem a49564 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1239.g49564 ⟨trivial, trivial, trivial, trivial⟩

theorem a49565 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1239.g49565 ⟨trivial, a49564, trivial⟩

theorem a49566 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1239.g49566 ⟨trivial, a49565, trivial, trivial⟩

theorem a49567 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1239.g49567 ⟨trivial, trivial, trivial⟩

theorem a49568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1239.g49568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49569 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1239.g49569 ⟨a49568, trivial, trivial⟩

theorem a49570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1239.g49570 ⟨trivial, a49569, trivial⟩

theorem a49571 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1239.g49571 ⟨trivial, a49570, trivial⟩

theorem a49572 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1239.g49572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49573 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1239.g49573 ⟨a49572, a49571, a49567, trivial⟩

theorem a49574 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1239.g49574 ⟨trivial, a49573, trivial⟩

theorem a49575 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1239.g49575 ⟨trivial, trivial, trivial, trivial⟩

theorem a49576 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1239.g49576 ⟨trivial, trivial, a49575, trivial⟩

theorem a49577 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 495 Block1239.g49577 ⟨trivial, trivial, trivial, trivial, a49576, trivial, trivial, trivial, trivial, trivial⟩

theorem a49578 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1239.g49578 ⟨a49577, a49574, trivial, a49566, trivial, trivial, trivial, a49563, trivial⟩

theorem a49579 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1239.g49579 ⟨a49578, a49557, trivial, trivial, a49545, trivial⟩

theorem a49580 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1239.g49580 ⟨a49579, a49528, trivial⟩

theorem a49581 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1239.g49581 ⟨trivial, trivial, trivial⟩

theorem a49582 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1239.g49582 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49583 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1239.g49583 ⟨a49582, a49581, trivial⟩

theorem a49584 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1239.g49584 ⟨trivial, a49583, trivial⟩

theorem a49585 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1239.g49585 ⟨a49584, a49580, trivial⟩

theorem a49586 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1239.g49586 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49587 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1239.g49587 ⟨a49586, trivial, trivial⟩

theorem a49588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1239.g49588 ⟨a49587, trivial, trivial⟩

theorem a49589 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1239.g49589 ⟨trivial, trivial, trivial⟩

theorem a49590 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1239.g49590 ⟨trivial, trivial, trivial⟩

theorem a49591 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1239.g49591 ⟨trivial, a49590, trivial⟩

theorem a49592 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1239.g49592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1239.g49593 ⟨a49592, a49591, trivial, trivial, a49589, trivial⟩

theorem a49594 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1239.g49594 ⟨a49593, a49588, trivial⟩

theorem a49595 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1239.g49595 ⟨trivial, trivial, trivial⟩

theorem a49596 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1239.g49596 ⟨trivial, trivial, trivial⟩

theorem a49597 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1239.g49597 ⟨trivial, trivial, a49596, trivial⟩

theorem a49598 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1239.g49598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49599 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1239.g49599 ⟨a49598, trivial, trivial, trivial, a49597, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
