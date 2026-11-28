module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2536
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2537
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2538
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2539
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0627
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0631
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0632
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0633

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a101440 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2536.g101440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101441 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2536.g101441 ⟨a101440, a101439, a101432, a101430, a101429, trivial⟩

theorem a101442 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2536.g101442 ⟨trivial, trivial, trivial, trivial⟩

theorem a101443 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2536.g101443 ⟨trivial, trivial, a101442, trivial⟩

theorem a101444 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2536.g101444 ⟨trivial, trivial, trivial, trivial⟩

theorem a101445 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2536.g101445 ⟨trivial, a101444, trivial⟩

theorem a101446 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2536.g101446 ⟨trivial, a101445, a101443, trivial, trivial⟩

theorem a101447 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2536.g101447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101448 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2536.g101448 ⟨trivial, trivial, a101447, trivial⟩

theorem a101449 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2536.g101449 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101450 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2536.g101450 ⟨trivial, trivial, trivial, trivial⟩

theorem a101451 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2536.g101451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101452 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2536.g101452 ⟨trivial, trivial, trivial, a101451, trivial⟩

theorem a101453 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2536.g101453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101454 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2536.g101454 ⟨a101453, a101452, trivial, trivial⟩

theorem a101455 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2536.g101455 ⟨trivial, a101454, trivial⟩

theorem a101456 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2536.g101456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101457 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2536.g101457 ⟨a101456, a101455, a101450, a101449, trivial, trivial⟩

theorem a101458 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2536.g101458 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101459 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2536.g101459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101460 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2536.g101460 ⟨trivial, trivial, a101459, trivial⟩

theorem a101461 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2536.g101461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101462 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2536.g101462 ⟨trivial, trivial, trivial, trivial⟩

theorem a101463 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2536.g101463 ⟨trivial, a101462, trivial⟩

theorem a101464 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2536.g101464 ⟨trivial, a101463, trivial, trivial⟩

theorem a101465 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2536.g101465 ⟨trivial, trivial, trivial, trivial⟩

theorem a101466 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2536.g101466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101467 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2536.g101467 ⟨a101466, a101465, trivial, trivial⟩

theorem a101468 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2536.g101468 ⟨trivial, a101467, trivial⟩

theorem a101469 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2536.g101469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101470 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2536.g101470 ⟨a101469, a101468, a101464, a101461, trivial, trivial⟩

theorem a101471 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2536.g101471 ⟨trivial, a101470, trivial⟩

theorem a101472 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2536.g101472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101473 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2536.g101473 ⟨a101472, a101471, a101460, a101458, a101457, trivial⟩

theorem a101474 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2536.g101474 ⟨trivial, a101473, trivial⟩

theorem a101475 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2536.g101475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101476 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2536.g101476 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101477 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2536.g101477 ⟨a101476, trivial⟩

theorem a101478 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2536.g101478 ⟨a101477, trivial, trivial, trivial, trivial, trivial⟩

theorem a101479 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2536.g101479 ⟨a101478, trivial⟩

theorem a101480 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2537.g101480 ⟨a101479, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a101475, trivial⟩

theorem a101481 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2537.g101481 ⟨a101480, a101474, a101448, a101446, trivial, trivial, trivial, trivial, a101441, trivial⟩

theorem a101482 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2537.g101482 ⟨a101481, a101420, a101245, a101221, trivial, trivial, a101215, trivial⟩

theorem a101483 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2537.g101483 ⟨a101482, a101093, a100428, a100391, trivial⟩

theorem a101484 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2537.g101484 ⟨a101483, trivial⟩

theorem a101485 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2537.g101485 ⟨trivial, trivial, trivial⟩

theorem a101486 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2537.g101486 ⟨trivial, trivial, trivial, trivial⟩

theorem a101487 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101487 ⟨trivial, a101486, trivial⟩

theorem a101488 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2537.g101488 ⟨trivial, a101487, trivial, trivial, trivial, trivial⟩

theorem a101489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2537.g101489 ⟨a101488, trivial, a101485, trivial⟩

theorem a101490 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2537.g101490 ⟨trivial, trivial, trivial, trivial⟩

theorem a101491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2537.g101491 ⟨trivial, trivial, trivial⟩

theorem a101492 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2537.g101492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101493 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2537.g101493 ⟨a101492, a101491, trivial, trivial⟩

theorem a101494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101494 ⟨trivial, a101493, trivial⟩

theorem a101495 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101495 ⟨trivial, a101494, trivial⟩

theorem a101496 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2537.g101496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101497 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101497 ⟨trivial, a101496, trivial⟩

theorem a101498 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101498 ⟨trivial, a101497, trivial⟩

theorem a101499 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2537.g101499 ⟨trivial, trivial, a101498, trivial, trivial, trivial, trivial⟩

theorem a101500 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2537.g101500 ⟨a101499, a101495, a101490, trivial⟩

theorem a101501 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101501 ⟨trivial, a101500, trivial⟩

theorem a101502 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2537.g101502 ⟨trivial, trivial, trivial, trivial⟩

theorem a101503 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2537.g101503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101504 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101504 ⟨trivial, a101503, trivial⟩

theorem a101505 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2537.g101505 ⟨trivial, a101504, trivial, trivial, trivial, a101502, trivial⟩

theorem a101506 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2537.g101506 ⟨a101505, a101501, a101489, trivial⟩

theorem a101507 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2537.g101507 ⟨trivial, trivial, trivial, trivial⟩

theorem a101508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2537.g101508 ⟨trivial, trivial, trivial⟩

theorem a101509 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2537.g101509 ⟨trivial, trivial, trivial, trivial⟩

theorem a101510 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2537.g101510 ⟨trivial, a101509, trivial, trivial, trivial, trivial⟩

theorem a101511 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2537.g101511 ⟨a101510, a101508, trivial, trivial⟩

theorem a101512 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2537.g101512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101513 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2537.g101513 ⟨a101512, trivial, trivial, trivial⟩

theorem a101514 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2537.g101514 ⟨trivial, trivial, trivial, trivial⟩

theorem a101515 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2537.g101515 ⟨trivial, trivial, trivial, trivial⟩

theorem a101516 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101516 ⟨trivial, a101515, trivial⟩

theorem a101517 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2537.g101517 ⟨trivial, a101516, trivial⟩

theorem a101518 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2537.g101518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101519 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2537.g101519 ⟨trivial, trivial, trivial⟩

theorem a101520 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2538.g101520 ⟨trivial, trivial, a101519, trivial, trivial, trivial, a101518, trivial⟩

theorem a101521 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2538.g101521 ⟨a101520, a101517, a101514, trivial⟩

theorem a101522 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101522 ⟨trivial, a101521, trivial⟩

theorem a101523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2538.g101523 ⟨trivial, a101522, a101513, trivial⟩

theorem a101524 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2538.g101524 ⟨trivial, trivial, trivial, trivial⟩

theorem a101525 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2538.g101525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101526 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101526 ⟨trivial, a101525, trivial⟩

theorem a101527 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2538.g101527 ⟨trivial, a101526, trivial, trivial⟩

theorem a101528 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2538.g101528 ⟨trivial, trivial, trivial, trivial⟩

theorem a101529 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101529 ⟨trivial, a101528, trivial⟩

theorem a101530 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2538.g101530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101531 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2538.g101531 ⟨a101530, a101529, a101527, trivial, trivial, trivial, a101524, trivial⟩

theorem a101532 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2538.g101532 ⟨a101531, a101523, a101511, trivial⟩

theorem a101533 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2538.g101533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101534 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2538.g101534 ⟨a101533, trivial, trivial, trivial⟩

theorem a101535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101535 ⟨trivial, a101534, trivial⟩

theorem a101536 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101536 ⟨trivial, a101535, trivial⟩

theorem a101537 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2538.g101537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2538.g101538 ⟨a101537, a101536, trivial, trivial⟩

theorem a101539 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101539 ⟨trivial, a101538, trivial⟩

theorem a101540 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2538.g101540 ⟨trivial, trivial, trivial, trivial⟩

theorem a101541 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101541 ⟨trivial, a101540, trivial⟩

theorem a101542 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2538.g101542 ⟨trivial, a101541, trivial, trivial, trivial⟩

theorem a101543 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2538.g101543 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101544 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101544 ⟨trivial, a101543, trivial⟩

theorem a101545 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2538.g101545 ⟨trivial, a101544, trivial, trivial, trivial⟩

theorem a101546 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101546 ⟨trivial, a101545, trivial⟩

theorem a101547 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2538.g101547 ⟨trivial, a101546, trivial, trivial⟩

theorem a101548 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2538.g101548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101549 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101549 ⟨trivial, a101548, trivial⟩

theorem a101550 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2538.g101550 ⟨trivial, a101549, a101547, trivial, trivial, a101542, trivial⟩

theorem a101551 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2538.g101551 ⟨a101550, a101539, a101532, trivial⟩

theorem a101552 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2538.g101552 ⟨trivial, trivial, trivial, trivial⟩

theorem a101553 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101553 ⟨trivial, a101552, trivial⟩

theorem a101554 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2538.g101554 ⟨a101553, a101551, trivial⟩

theorem a101555 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2538.g101555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101556 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2538.g101556 ⟨trivial, a101555, trivial, trivial⟩

theorem a101557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2538.g101557 ⟨trivial, trivial, trivial, trivial⟩

theorem a101558 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2538.g101558 ⟨trivial, a101557, trivial⟩

theorem a101559 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2538.g101559 ⟨trivial, a101558, trivial, a101556, trivial⟩

theorem a101560 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2539.g101560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101561 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2539.g101561 ⟨trivial, trivial, trivial, trivial⟩

theorem a101562 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2539.g101562 ⟨trivial, a101561, trivial⟩

theorem a101563 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2539.g101563 ⟨trivial, a101562, a101560, trivial, trivial⟩

theorem a101564 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2539.g101564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101565 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2539.g101565 ⟨trivial, a101564, trivial⟩

theorem a101566 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2539.g101566 ⟨trivial, a101565, trivial, a101563, trivial⟩

theorem a101567 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2539.g101567 ⟨trivial, a101566, trivial⟩

theorem a101568 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2539.g101568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101569 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2539.g101569 ⟨a101568, a101567, trivial, trivial, trivial, trivial, a101559, trivial⟩

theorem a101570 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2539.g101570 ⟨a101569, a101554, a101507, a101506, trivial⟩

theorem a101571 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2539.g101571 ⟨a101570, trivial⟩

theorem a101572 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2539.g101572 ⟨a101571, a101484, trivial⟩

theorem a101573 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2539.g101573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101574 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2539.g101574 ⟨trivial, a101573, trivial⟩

theorem a101575 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2539.g101575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101576 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2539.g101576 ⟨a101575, a101574, trivial, trivial, trivial⟩

theorem a101577 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2539.g101577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101578 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2539.g101578 ⟨a101577, a101576, trivial⟩

theorem a101579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2539.g101579 ⟨a101578, trivial⟩

theorem a101580 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2539.g101580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101581 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2539.g101581 ⟨trivial, a101580, trivial⟩

theorem a101582 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2539.g101582 ⟨trivial, a101581, trivial, trivial, trivial⟩

theorem a101583 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2539.g101583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101584 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2539.g101584 ⟨a101583, a101582, trivial⟩

theorem a101585 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2539.g101585 ⟨a101584, trivial⟩

theorem a101586 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2539.g101586 ⟨trivial, a101585, a101579, trivial⟩

theorem a101587 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2539.g101587 ⟨trivial, trivial, trivial⟩

theorem a101588 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2539.g101588 ⟨a101587, trivial⟩

theorem a101589 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2539.g101589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101590 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2539.g101590 ⟨trivial, a101589, trivial⟩

theorem a101591 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2539.g101591 ⟨trivial, a101590, trivial, trivial, trivial, trivial⟩

theorem a101592 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2539.g101592 ⟨trivial, a101591, trivial⟩

theorem a101593 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2539.g101593 ⟨a101592, trivial⟩

theorem a101594 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2539.g101594 ⟨trivial, a101593, a101588, trivial, trivial, trivial⟩

theorem a101595 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2539.g101595 ⟨a101594, trivial, a101586, trivial⟩

theorem a101596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2539.g101596 ⟨a101595, trivial⟩

theorem a101597 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2539.g101597 ⟨trivial, trivial, trivial, trivial⟩

theorem a101598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2539.g101598 ⟨trivial, trivial, trivial, trivial⟩

theorem a101599 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2539.g101599 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
