module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0736
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0737
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0738
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0739
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0183

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a29440 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0736.g29440 ⟨a29439, a29433, a29427, trivial, trivial, trivial⟩

theorem a29441 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0736.g29441 ⟨a29440, a29424, trivial⟩

theorem a29442 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0736.g29442 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29443 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0736.g29443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29444 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0736.g29444 ⟨a29443, a29442, trivial⟩

theorem a29445 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0736.g29445 ⟨trivial, trivial, trivial, trivial⟩

theorem a29446 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0736.g29446 ⟨trivial, a29445, trivial⟩

theorem a29447 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0736.g29447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29448 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0736.g29448 ⟨a29447, trivial, trivial⟩

theorem a29449 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0736.g29449 ⟨trivial, a29448, trivial⟩

theorem a29450 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0736.g29450 ⟨trivial, a29449, trivial, trivial⟩

theorem a29451 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0736.g29451 ⟨trivial, trivial, trivial, trivial⟩

theorem a29452 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0736.g29452 ⟨trivial, trivial, trivial, trivial⟩

theorem a29453 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0736.g29453 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29454 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0736.g29454 ⟨trivial, a29453, trivial⟩

theorem a29455 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0736.g29455 ⟨trivial, a29454, trivial, trivial, trivial⟩

theorem a29456 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0736.g29456 ⟨trivial, a29455, trivial⟩

theorem a29457 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0736.g29457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29458 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0736.g29458 ⟨a29457, a29456, trivial, a29452, trivial, trivial, trivial, a29451, trivial⟩

theorem a29459 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0736.g29459 ⟨a29458, a29450, a29446, trivial, a29444, trivial⟩

theorem a29460 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0736.g29460 ⟨a29459, a29441, trivial⟩

theorem a29461 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0736.g29461 ⟨trivial, trivial, trivial⟩

theorem a29462 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0736.g29462 ⟨trivial, a29461, trivial⟩

theorem a29463 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0736.g29463 ⟨trivial, a29462, trivial⟩

theorem a29464 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0736.g29464 ⟨a29463, a29460, trivial⟩

theorem a29465 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0736.g29465 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29466 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0736.g29466 ⟨trivial, trivial, trivial, a29465, trivial⟩

theorem a29467 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0736.g29467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29468 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0736.g29468 ⟨trivial, trivial, a29467, trivial⟩

theorem a29469 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0736.g29469 ⟨trivial, a29468, trivial⟩

theorem a29470 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0736.g29470 ⟨trivial, a29469, trivial, trivial, trivial, trivial, trivial⟩

theorem a29471 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0736.g29471 ⟨a29470, trivial, a29466, trivial⟩

theorem a29472 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0736.g29472 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29473 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0736.g29473 ⟨trivial, a29472, trivial⟩

theorem a29474 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0736.g29474 ⟨trivial, a29473, trivial, trivial, trivial, trivial⟩

theorem a29475 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0736.g29475 ⟨a29474, a29471, trivial⟩

theorem a29476 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0736.g29476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29477 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0736.g29477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29478 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0736.g29478 ⟨a29477, trivial, a29476, trivial, trivial⟩

theorem a29479 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0736.g29479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29480 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0737.g29480 ⟨a29479, a29478, trivial⟩

theorem a29481 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29481 ⟨trivial, a29480, trivial⟩

theorem a29482 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0737.g29482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29483 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29483 ⟨trivial, a29482, trivial⟩

theorem a29484 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0737.g29484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29485 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0737.g29485 ⟨trivial, trivial, a29484, trivial⟩

theorem a29486 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29486 ⟨trivial, a29485, trivial⟩

theorem a29487 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0737.g29487 ⟨trivial, a29486, trivial, trivial, trivial, trivial, a29483, trivial⟩

theorem a29488 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0737.g29488 ⟨a29487, a29481, a29475, trivial⟩

theorem a29489 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0737.g29489 ⟨trivial, trivial, trivial, trivial⟩

theorem a29490 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0737.g29490 ⟨trivial, trivial, a29489, trivial⟩

theorem a29491 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0737.g29491 ⟨trivial, trivial, trivial, trivial⟩

theorem a29492 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29492 ⟨trivial, a29491, trivial⟩

theorem a29493 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0737.g29493 ⟨trivial, a29492, a29490, trivial⟩

theorem a29494 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0737.g29494 ⟨trivial, trivial, trivial⟩

theorem a29495 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0737.g29495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29496 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0737.g29496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29497 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0737.g29497 ⟨a29496, a29495, trivial⟩

theorem a29498 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29498 ⟨trivial, a29497, trivial⟩

theorem a29499 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0737.g29499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29500 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0737.g29500 ⟨a29499, a29498, a29494, trivial⟩

theorem a29501 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0737.g29501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29502 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0737.g29502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29503 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29503 ⟨trivial, a29502, trivial⟩

theorem a29504 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0737.g29504 ⟨trivial, a29503, trivial, trivial, trivial, trivial, trivial⟩

theorem a29505 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0737.g29505 ⟨a29504, trivial, a29501, trivial⟩

theorem a29506 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0737.g29506 ⟨trivial, trivial, trivial, trivial⟩

theorem a29507 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0737.g29507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29508 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0737.g29508 ⟨a29507, trivial, trivial, trivial, trivial, trivial⟩

theorem a29509 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0737.g29509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29510 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29510 ⟨trivial, a29509, trivial⟩

theorem a29511 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29511 ⟨trivial, a29510, trivial⟩

theorem a29512 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0737.g29512 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29513 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0737.g29513 ⟨trivial, trivial, trivial, trivial⟩

theorem a29514 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0737.g29514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29515 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29515 ⟨trivial, a29514, trivial⟩

theorem a29516 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 78 Block0737.g29516 ⟨trivial, a29515, a29513, trivial, trivial, trivial, a29512, trivial⟩

theorem a29517 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0737.g29517 ⟨a29516, a29511, a29508, trivial⟩

theorem a29518 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0737.g29518 ⟨trivial, a29517, trivial⟩

theorem a29519 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0737.g29519 ⟨trivial, trivial, trivial, trivial⟩

theorem a29520 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0738.g29520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29521 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29521 ⟨trivial, a29520, trivial⟩

theorem a29522 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0738.g29522 ⟨trivial, a29521, trivial, trivial, trivial, trivial, a29519, trivial⟩

theorem a29523 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0738.g29523 ⟨a29522, a29518, a29506, a29505, trivial⟩

theorem a29524 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29524 ⟨trivial, a29523, trivial⟩

theorem a29525 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0738.g29525 ⟨trivial, trivial, trivial, trivial⟩

theorem a29526 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0738.g29526 ⟨a29525, a29524, a29500, trivial⟩

theorem a29527 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0738.g29527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29528 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0738.g29528 ⟨a29527, trivial, trivial, trivial, trivial⟩

theorem a29529 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0738.g29529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29530 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29530 ⟨trivial, a29529, trivial⟩

theorem a29531 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0738.g29531 ⟨trivial, a29530, trivial, trivial, trivial, trivial, trivial⟩

theorem a29532 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0738.g29532 ⟨a29531, a29528, trivial⟩

theorem a29533 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0738.g29533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29534 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0738.g29534 ⟨a29533, trivial, trivial, trivial, trivial, trivial⟩

theorem a29535 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0738.g29535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29536 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29536 ⟨trivial, a29535, trivial⟩

theorem a29537 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0738.g29537 ⟨trivial, a29536, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29538 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0738.g29538 ⟨a29537, a29534, trivial⟩

theorem a29539 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29539 ⟨trivial, a29538, trivial⟩

theorem a29540 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0738.g29540 ⟨trivial, trivial, trivial⟩

theorem a29541 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0738.g29541 ⟨trivial, trivial, trivial, trivial⟩

theorem a29542 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29542 ⟨trivial, a29541, trivial⟩

theorem a29543 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0738.g29543 ⟨trivial, a29542, trivial, trivial, trivial, trivial, a29540, trivial⟩

theorem a29544 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0738.g29544 ⟨a29543, a29539, a29532, trivial⟩

theorem a29545 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29545 ⟨trivial, a29544, trivial⟩

theorem a29546 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0738.g29546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29547 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29547 ⟨trivial, a29546, trivial⟩

theorem a29548 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0738.g29548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29549 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0738.g29549 ⟨trivial, trivial, trivial, a29548, trivial, trivial⟩

theorem a29550 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29550 ⟨trivial, a29549, trivial⟩

theorem a29551 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29551 ⟨trivial, a29550, trivial⟩

theorem a29552 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0738.g29552 ⟨trivial, a29551, trivial, a29547, trivial⟩

theorem a29553 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0738.g29553 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29554 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0738.g29554 ⟨a29553, trivial⟩

theorem a29555 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0738.g29555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29556 : GoodAt (mkPar 11 4) tab11 [1, 2, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0738.g29556 ⟨a29555, trivial⟩

theorem a29557 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0738.g29557 ⟨trivial, a29556, a29554, trivial⟩

theorem a29558 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0738.g29558 ⟨trivial, trivial, trivial, trivial⟩

theorem a29559 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0738.g29559 ⟨trivial, a29558, trivial⟩

theorem a29560 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0739.g29560 ⟨trivial, a29559, trivial, trivial, trivial⟩

theorem a29561 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0739.g29561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29562 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0739.g29562 ⟨trivial, trivial, trivial, trivial⟩

theorem a29563 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0739.g29563 ⟨trivial, a29562, trivial, trivial, trivial⟩

theorem a29564 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0739.g29564 ⟨trivial, a29563, trivial⟩

theorem a29565 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0739.g29565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29566 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0739.g29566 ⟨a29565, a29564, trivial, trivial, a29561, trivial⟩

theorem a29567 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0739.g29567 ⟨a29566, trivial⟩

theorem a29568 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0739.g29568 ⟨trivial, a29567, a29560, trivial⟩

theorem a29569 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0739.g29569 ⟨trivial, trivial, trivial, trivial⟩

theorem a29570 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0739.g29570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29571 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0739.g29571 ⟨trivial, trivial, a29570, trivial⟩

theorem a29572 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0739.g29572 ⟨trivial, a29571, trivial⟩

theorem a29573 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0739.g29573 ⟨trivial, a29572, trivial, a29569, trivial⟩

theorem a29574 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0739.g29574 ⟨trivial, a29573, trivial⟩

theorem a29575 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0739.g29575 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29576 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0739.g29576 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29577 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0739.g29577 ⟨a29576, trivial⟩

theorem a29578 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0739.g29578 ⟨a29577, trivial, trivial, trivial, a29575, trivial⟩

theorem a29579 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0739.g29579 ⟨a29578, a29574, a29568, a29557, trivial, a29552, trivial⟩

theorem a29580 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0739.g29580 ⟨a29579, a29545, a29526, a29493, trivial, a29488, trivial⟩

theorem a29581 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0739.g29581 ⟨a29580, a29464, a29413, trivial, trivial⟩

theorem a29582 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0739.g29582 ⟨a29581, a29356, trivial⟩

theorem a29583 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0739.g29583 ⟨trivial, trivial, trivial⟩

theorem a29584 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0739.g29584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29585 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0739.g29585 ⟨a29584, a29583, trivial⟩

theorem a29586 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0739.g29586 ⟨a29585, trivial⟩

theorem a29587 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0739.g29587 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29588 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0739.g29588 ⟨a29587, trivial, trivial, trivial⟩

theorem a29589 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0739.g29589 ⟨trivial, a29588, trivial⟩

theorem a29590 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0739.g29590 ⟨trivial, a29589, trivial⟩

theorem a29591 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0739.g29591 ⟨trivial, trivial, trivial, trivial⟩

theorem a29592 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0739.g29592 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29593 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0739.g29593 ⟨trivial, a29592, trivial⟩

theorem a29594 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0739.g29594 ⟨trivial, a29593, trivial⟩

theorem a29595 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0739.g29595 ⟨trivial, trivial, trivial, trivial⟩

theorem a29596 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0739.g29596 ⟨a29595, trivial⟩

theorem a29597 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0739.g29597 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29598 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0739.g29598 ⟨a29597, a29596, a29594, trivial, a29591, trivial⟩

theorem a29599 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0739.g29599 ⟨a29598, a29590, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
