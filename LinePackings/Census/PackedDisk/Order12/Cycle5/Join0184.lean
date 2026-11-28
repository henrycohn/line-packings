module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0736
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0737
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0738
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0739
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0183

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a29440 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0736.g29440 ⟨trivial, trivial, trivial⟩

theorem a29441 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0736.g29441 ⟨trivial, a29440, trivial⟩

theorem a29442 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0736.g29442 ⟨trivial, a29441, trivial, trivial⟩

theorem a29443 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0736.g29443 ⟨trivial, trivial, a29442, trivial⟩

theorem a29444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0736.g29444 ⟨trivial, trivial, trivial⟩

theorem a29445 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0736.g29445 ⟨trivial, a29444, trivial⟩

theorem a29446 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0736.g29446 ⟨trivial, a29445, trivial, trivial⟩

theorem a29447 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0736.g29447 ⟨trivial, a29446, trivial⟩

theorem a29448 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0736.g29448 ⟨trivial, a29447, a29443, trivial⟩

theorem a29449 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0736.g29449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29450 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0736.g29450 ⟨a29449, trivial, trivial⟩

theorem a29451 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0736.g29451 ⟨trivial, trivial, a29450, trivial⟩

theorem a29452 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0736.g29452 ⟨trivial, trivial, trivial, trivial⟩

theorem a29453 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0736.g29453 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29454 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0736.g29454 ⟨a29453, trivial, a29452, trivial⟩

theorem a29455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0736.g29455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29456 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0736.g29456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29457 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0736.g29457 ⟨a29456, trivial, trivial, trivial, trivial, a29455, trivial⟩

theorem a29458 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0736.g29458 ⟨a29457, a29454, trivial⟩

theorem a29459 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0736.g29459 ⟨trivial, a29458, trivial⟩

theorem a29460 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0736.g29460 ⟨trivial, trivial, trivial, trivial⟩

theorem a29461 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0736.g29461 ⟨trivial, trivial, a29460, trivial⟩

theorem a29462 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0736.g29462 ⟨trivial, trivial, trivial, trivial⟩

theorem a29463 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0736.g29463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29464 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0736.g29464 ⟨trivial, trivial, trivial, trivial⟩

theorem a29465 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0736.g29465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29466 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0736.g29466 ⟨a29465, trivial, a29464, trivial⟩

theorem a29467 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0736.g29467 ⟨trivial, a29466, trivial⟩

theorem a29468 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0736.g29468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29469 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0736.g29469 ⟨a29468, a29467, trivial, a29463, a29462, trivial, trivial, a29461, trivial⟩

theorem a29470 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0736.g29470 ⟨a29469, a29459, trivial, trivial⟩

theorem a29471 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0736.g29471 ⟨trivial, a29470, trivial⟩

theorem a29472 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0736.g29472 ⟨trivial, trivial, trivial, trivial⟩

theorem a29473 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0736.g29473 ⟨trivial, trivial, trivial, trivial⟩

theorem a29474 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0736.g29474 ⟨trivial, trivial, trivial, trivial⟩

theorem a29475 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0736.g29475 ⟨trivial, trivial, a29474, trivial⟩

theorem a29476 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0736.g29476 ⟨trivial, a29475, trivial⟩

theorem a29477 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0736.g29477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29478 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0736.g29478 ⟨a29477, a29476, trivial, trivial, trivial⟩

theorem a29479 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0736.g29479 ⟨trivial, a29478, trivial⟩

theorem a29480 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 174 Block0737.g29480 ⟨trivial, a29479, trivial, a29473, trivial, trivial, trivial, a29472, trivial⟩

theorem a29481 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0737.g29481 ⟨a29480, a29471, a29451, a29448, trivial, trivial, a29439, trivial⟩

theorem a29482 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0737.g29482 ⟨a29481, a29429, trivial, trivial⟩

theorem a29483 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0737.g29483 ⟨trivial, trivial, trivial⟩

theorem a29484 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0737.g29484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29485 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29485 ⟨trivial, a29484, trivial⟩

theorem a29486 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0737.g29486 ⟨trivial, trivial, trivial, trivial, trivial, a29485, trivial⟩

theorem a29487 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0737.g29487 ⟨a29486, a29483, trivial, trivial⟩

theorem a29488 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0737.g29488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29489 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0737.g29489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a29488, trivial⟩

theorem a29490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0737.g29490 ⟨a29489, trivial, a29487, trivial⟩

theorem a29491 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0737.g29491 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29492 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0737.g29492 ⟨a29491, trivial, trivial⟩

theorem a29493 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29493 ⟨trivial, a29492, trivial⟩

theorem a29494 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0737.g29494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0737.g29495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29496 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0737.g29496 ⟨a29495, a29494, trivial⟩

theorem a29497 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29497 ⟨trivial, a29496, trivial⟩

theorem a29498 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29498 ⟨trivial, a29497, trivial⟩

theorem a29499 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0737.g29499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29500 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0737.g29500 ⟨a29499, a29498, trivial⟩

theorem a29501 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0737.g29501 ⟨trivial, trivial, trivial, trivial⟩

theorem a29502 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0737.g29502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29503 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0737.g29503 ⟨a29502, a29501, trivial⟩

theorem a29504 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0737.g29504 ⟨a29503, trivial⟩

theorem a29505 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0737.g29505 ⟨trivial, trivial, trivial, trivial⟩

theorem a29506 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0737.g29506 ⟨trivial, trivial, a29505, trivial, trivial⟩

theorem a29507 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0737.g29507 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29508 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29508 ⟨trivial, a29507, trivial⟩

theorem a29509 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0737.g29509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29510 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0737.g29510 ⟨a29509, a29508, trivial, a29506, trivial⟩

theorem a29511 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0737.g29511 ⟨trivial, trivial, trivial, trivial⟩

theorem a29512 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29512 ⟨trivial, a29511, trivial⟩

theorem a29513 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29513 ⟨trivial, a29512, trivial⟩

theorem a29514 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29514 ⟨trivial, a29513, trivial⟩

theorem a29515 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0737.g29515 ⟨trivial, trivial, trivial⟩

theorem a29516 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0737.g29516 ⟨trivial, a29515, trivial⟩

theorem a29517 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0737.g29517 ⟨trivial, trivial, trivial, trivial⟩

theorem a29518 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0737.g29518 ⟨trivial, trivial, a29517, trivial⟩

theorem a29519 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0737.g29519 ⟨a29518, trivial⟩

theorem a29520 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0738.g29520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29521 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0738.g29521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a29520, trivial⟩

theorem a29522 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0738.g29522 ⟨a29521, a29519, a29516, a29514, trivial, trivial, trivial, trivial, a29510, trivial⟩

theorem a29523 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0738.g29523 ⟨a29522, a29504, a29500, a29493, trivial, trivial, a29490, trivial⟩

theorem a29524 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0738.g29524 ⟨a29523, trivial, trivial⟩

theorem a29525 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29525 ⟨trivial, a29524, trivial⟩

theorem a29526 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0738.g29526 ⟨trivial, trivial, trivial, trivial⟩

theorem a29527 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0738.g29527 ⟨trivial, trivial, trivial⟩

theorem a29528 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0738.g29528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29529 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 110 Block0738.g29529 ⟨a29528, trivial, trivial, a29527, trivial, trivial, trivial, a29526, trivial⟩

theorem a29530 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0738.g29530 ⟨a29529, trivial, trivial, trivial⟩

theorem a29531 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0738.g29531 ⟨trivial, trivial, trivial, trivial⟩

theorem a29532 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0738.g29532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29533 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0738.g29533 ⟨a29532, a29531, trivial⟩

theorem a29534 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29534 ⟨trivial, a29533, trivial⟩

theorem a29535 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0738.g29535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29536 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0738.g29536 ⟨a29535, a29534, trivial, trivial⟩

theorem a29537 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29537 ⟨trivial, a29536, trivial⟩

theorem a29538 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29538 ⟨trivial, a29537, trivial⟩

theorem a29539 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29539 ⟨trivial, a29538, trivial⟩

theorem a29540 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0738.g29540 ⟨trivial, trivial, trivial⟩

theorem a29541 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29541 ⟨trivial, a29540, trivial⟩

theorem a29542 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0738.g29542 ⟨trivial, a29541, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29543 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0738.g29543 ⟨a29542, trivial, trivial⟩

theorem a29544 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29544 ⟨trivial, a29543, trivial⟩

theorem a29545 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29545 ⟨trivial, a29544, trivial⟩

theorem a29546 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0738.g29546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29547 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0738.g29547 ⟨a29546, trivial, trivial, trivial⟩

theorem a29548 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0738.g29548 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0738.g29549 ⟨a29548, a29547, trivial⟩

theorem a29550 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29550 ⟨trivial, a29549, trivial⟩

theorem a29551 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0738.g29551 ⟨trivial, trivial, trivial, trivial⟩

theorem a29552 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0738.g29552 ⟨trivial, trivial, a29551, trivial⟩

theorem a29553 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0738.g29553 ⟨trivial, trivial, trivial, trivial⟩

theorem a29554 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0738.g29554 ⟨trivial, trivial, trivial, trivial⟩

theorem a29555 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0738.g29555 ⟨trivial, trivial, a29554, trivial⟩

theorem a29556 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0738.g29556 ⟨trivial, a29555, trivial⟩

theorem a29557 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0738.g29557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29558 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0738.g29558 ⟨a29557, a29556, trivial, a29553, trivial, trivial, trivial, a29552, trivial⟩

theorem a29559 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0738.g29559 ⟨a29558, a29550, trivial, trivial⟩

theorem a29560 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29560 ⟨trivial, a29559, trivial⟩

theorem a29561 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0739.g29561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0739.g29562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29563 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29563 ⟨trivial, a29562, trivial⟩

theorem a29564 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29564 ⟨trivial, a29563, trivial⟩

theorem a29565 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29565 ⟨trivial, a29564, trivial⟩

theorem a29566 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0739.g29566 ⟨trivial, trivial, trivial, trivial⟩

theorem a29567 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29567 ⟨trivial, a29566, trivial⟩

theorem a29568 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0739.g29568 ⟨trivial, a29567, trivial, trivial, trivial⟩

theorem a29569 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29569 ⟨trivial, a29568, trivial⟩

theorem a29570 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 350 Block0739.g29570 ⟨trivial, a29569, trivial, a29565, trivial, trivial, trivial, trivial, a29561, trivial⟩

theorem a29571 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0739.g29571 ⟨a29570, a29560, a29545, a29539, trivial, trivial, a29530, trivial⟩

theorem a29572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0739.g29572 ⟨a29571, a29525, trivial, trivial⟩

theorem a29573 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0739.g29573 ⟨trivial, trivial, trivial, trivial⟩

theorem a29574 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29574 ⟨trivial, a29573, trivial⟩

theorem a29575 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0739.g29575 ⟨a29574, a29572, trivial⟩

theorem a29576 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0739.g29576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29577 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0739.g29577 ⟨a29576, trivial, trivial⟩

theorem a29578 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29578 ⟨trivial, a29577, trivial⟩

theorem a29579 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0739.g29579 ⟨trivial, a29578, trivial, trivial, trivial⟩

theorem a29580 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0739.g29580 ⟨trivial, trivial, trivial, trivial⟩

theorem a29581 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0739.g29581 ⟨trivial, trivial, trivial, trivial⟩

theorem a29582 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0739.g29582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29583 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 110 Block0739.g29583 ⟨a29582, trivial, trivial, a29581, trivial, trivial, trivial, a29580, trivial⟩

theorem a29584 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0739.g29584 ⟨a29583, trivial, trivial⟩

theorem a29585 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29585 ⟨trivial, a29584, trivial⟩

theorem a29586 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0739.g29586 ⟨trivial, trivial, trivial, trivial⟩

theorem a29587 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29587 ⟨trivial, a29586, trivial⟩

theorem a29588 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0739.g29588 ⟨trivial, a29587, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29589 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0739.g29589 ⟨a29588, a29585, a29579, trivial, trivial⟩

theorem a29590 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0739.g29590 ⟨trivial, trivial, trivial, trivial⟩

theorem a29591 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0739.g29591 ⟨trivial, trivial, trivial, trivial⟩

theorem a29592 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0739.g29592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29593 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 110 Block0739.g29593 ⟨a29592, trivial, trivial, a29591, trivial, trivial, trivial, a29590, trivial⟩

theorem a29594 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0739.g29594 ⟨a29593, trivial, trivial, trivial⟩

theorem a29595 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29595 ⟨trivial, a29594, trivial⟩

theorem a29596 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0739.g29596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29597 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0739.g29597 ⟨trivial, a29596, trivial⟩

theorem a29598 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0739.g29598 ⟨trivial, a29597, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29599 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0739.g29599 ⟨a29598, a29595, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
