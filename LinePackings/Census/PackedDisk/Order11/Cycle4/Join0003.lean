module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0012
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0013
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0014
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0015
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0000
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0001
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0002

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a480 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0012.g480 ⟨a479, a266, a14, trivial, trivial⟩

theorem a481 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0012.g481 ⟨a480, trivial, trivial⟩

theorem a482 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0012.g482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a483 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0012.g483 ⟨a482, trivial, trivial, trivial⟩

theorem a484 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g484 ⟨trivial, a483, trivial⟩

theorem a485 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0012.g485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a486 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0012.g486 ⟨a485, a484, trivial, trivial⟩

theorem a487 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g487 ⟨a486, trivial⟩

theorem a488 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g488 ⟨trivial, a487, trivial⟩

theorem a489 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0012.g489 ⟨trivial, trivial, trivial, trivial⟩

theorem a490 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g490 ⟨trivial, a489, trivial⟩

theorem a491 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a492 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0012.g492 ⟨a491, a490, trivial, trivial⟩

theorem a493 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g493 ⟨a492, trivial⟩

theorem a494 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0012.g494 ⟨trivial, trivial, a493, trivial⟩

theorem a495 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g495 ⟨trivial, a494, trivial⟩

theorem a496 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a497 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g497 ⟨a496, trivial⟩

theorem a498 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0012.g498 ⟨trivial, trivial, a497, trivial⟩

theorem a499 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a500 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g500 ⟨trivial, a499, trivial⟩

theorem a501 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0012.g501 ⟨trivial, a500, trivial, trivial, trivial, trivial, trivial, a498, trivial⟩

theorem a502 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0012.g502 ⟨a501, a495, trivial, trivial, trivial, trivial, a488, trivial⟩

theorem a503 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0012.g503 ⟨a502, trivial, trivial⟩

theorem a504 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0012.g504 ⟨trivial, trivial, trivial, trivial⟩

theorem a505 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0012.g505 ⟨a504, trivial, trivial⟩

theorem a506 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0012.g506 ⟨trivial, trivial, trivial, trivial⟩

theorem a507 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0012.g507 ⟨a506, trivial, trivial⟩

theorem a508 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0012.g508 ⟨trivial, trivial, trivial⟩

theorem a509 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0012.g509 ⟨trivial, a508, trivial, trivial⟩

theorem a510 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0012.g510 ⟨a509, a507, trivial⟩

theorem a511 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0012.g511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a512 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0012.g512 ⟨a511, trivial, trivial, trivial⟩

theorem a513 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0012.g513 ⟨trivial, trivial, trivial⟩

theorem a514 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0012.g514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a515 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0012.g515 ⟨a514, a513, trivial, trivial, a512, trivial⟩

theorem a516 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0012.g516 ⟨a515, trivial, trivial⟩

theorem a517 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g517 ⟨trivial, a516, trivial⟩

theorem a518 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g518 ⟨trivial, a517, trivial⟩

theorem a519 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g519 ⟨trivial, a518, trivial⟩

theorem a520 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a521 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0013.g521 ⟨a520, trivial, trivial, trivial, trivial⟩

theorem a522 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g522 ⟨trivial, a521, trivial⟩

theorem a523 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a524 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0013.g524 ⟨a523, a522, trivial, trivial⟩

theorem a525 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g525 ⟨trivial, a524, trivial⟩

theorem a526 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g526 ⟨trivial, a525, trivial⟩

theorem a527 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g527 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a528 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g528 ⟨trivial, a527, trivial⟩

theorem a529 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a530 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0013.g530 ⟨a529, a528, trivial, trivial⟩

theorem a531 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g531 ⟨trivial, a530, trivial⟩

theorem a532 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g532 ⟨trivial, trivial, a531, trivial⟩

theorem a533 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g533 ⟨trivial, a532, trivial⟩

theorem a534 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a535 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g535 ⟨trivial, a534, trivial⟩

theorem a536 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g536 ⟨trivial, trivial, a535, trivial⟩

theorem a537 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a538 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g538 ⟨trivial, a537, trivial⟩

theorem a539 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 382 Block0013.g539 ⟨trivial, a538, trivial, trivial, trivial, trivial, trivial, trivial, a536, trivial⟩

theorem a540 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0013.g540 ⟨a539, a533, trivial, trivial, trivial, trivial, a526, trivial⟩

theorem a541 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0013.g541 ⟨a540, a519, trivial, trivial⟩

theorem a542 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g542 ⟨trivial, trivial, trivial, trivial⟩

theorem a543 : GoodAt (mkPar 11 4) tab11 [1, 4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g543 ⟨trivial, a542, trivial⟩

theorem a544 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0013.g544 ⟨a543, a541, trivial⟩

theorem a545 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a546 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0013.g546 ⟨a545, trivial, trivial⟩

theorem a547 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0013.g547 ⟨a546, trivial⟩

theorem a548 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g548 ⟨trivial, a547, trivial⟩

theorem a549 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g549 ⟨trivial, a548, trivial⟩

theorem a550 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0013.g550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a551 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0013.g551 ⟨a550, a549, trivial, trivial⟩

theorem a552 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g552 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a553 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g553 ⟨trivial, a552, trivial⟩

theorem a554 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a555 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0013.g555 ⟨a554, a553, trivial, trivial, trivial⟩

theorem a556 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g556 ⟨trivial, a555, trivial⟩

theorem a557 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g557 ⟨trivial, a556, trivial⟩

theorem a558 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g558 ⟨trivial, a557, trivial⟩

theorem a559 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g559 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a560 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g560 ⟨trivial, a559, trivial⟩

theorem a561 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g561 ⟨trivial, a560, trivial⟩

theorem a562 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g562 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a563 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g563 ⟨trivial, a562, trivial⟩

theorem a564 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0014.g564 ⟨trivial, trivial, a563, trivial⟩

theorem a565 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g565 ⟨trivial, a564, trivial⟩

theorem a566 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0014.g566 ⟨trivial, a565, trivial, trivial, trivial, trivial, trivial, a561, trivial⟩

theorem a567 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0014.g567 ⟨a566, a558, trivial, trivial, trivial⟩

theorem a568 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g568 ⟨trivial, a567, trivial⟩

theorem a569 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g569 ⟨trivial, trivial, trivial⟩

theorem a570 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0014.g570 ⟨trivial, a569, trivial, trivial, trivial⟩

theorem a571 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g571 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a572 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0014.g572 ⟨trivial, trivial, a571, trivial⟩

theorem a573 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0014.g573 ⟨trivial, trivial, a572, trivial⟩

theorem a574 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g574 ⟨trivial, a573, trivial⟩

theorem a575 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0014.g575 ⟨trivial, a574, trivial, trivial, trivial, trivial⟩

theorem a576 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g576 ⟨trivial, a575, trivial⟩

theorem a577 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0014.g577 ⟨trivial, a576, trivial, trivial, trivial, trivial, trivial, a570, trivial⟩

theorem a578 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0014.g578 ⟨a577, a568, trivial, trivial, trivial, trivial, trivial, a551, trivial⟩

theorem a579 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0014.g579 ⟨a578, a544, a510, a505, trivial, a503, trivial⟩

theorem a580 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0014.g580 ⟨a579, trivial, trivial⟩

theorem a581 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0014.g581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a582 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0014.g582 ⟨a581, trivial, trivial, trivial, trivial⟩

theorem a583 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g583 ⟨trivial, a582, trivial⟩

theorem a584 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g584 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a585 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0014.g585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a584, trivial⟩

theorem a586 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0014.g586 ⟨a585, a583, trivial, trivial⟩

theorem a587 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g587 ⟨trivial, a586, trivial⟩

theorem a588 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g588 ⟨trivial, a587, trivial⟩

theorem a589 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g589 ⟨trivial, trivial, trivial⟩

theorem a590 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g590 ⟨trivial, a589, trivial⟩

theorem a591 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g591 ⟨trivial, a590, trivial⟩

theorem a592 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g592 ⟨trivial, a591, trivial⟩

theorem a593 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0014.g593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a594 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g594 ⟨trivial, a593, trivial⟩

theorem a595 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0014.g595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a596 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0014.g596 ⟨a595, a594, trivial, trivial⟩

theorem a597 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g597 ⟨trivial, a596, trivial⟩

theorem a598 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g598 ⟨trivial, a597, trivial⟩

theorem a599 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g599 ⟨trivial, a598, trivial⟩

theorem a600 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a601 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g601 ⟨trivial, a600, trivial⟩

theorem a602 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0015.g602 ⟨trivial, trivial, a601, trivial⟩

theorem a603 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g603 ⟨trivial, trivial, trivial⟩

theorem a604 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0015.g604 ⟨trivial, trivial, a603, trivial⟩

theorem a605 : GoodAt (mkPar 11 4) tab11 [7, 6, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g605 ⟨trivial, a604, trivial⟩

theorem a606 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 382 Block0015.g606 ⟨trivial, a605, trivial, trivial, trivial, trivial, trivial, trivial, a602, trivial⟩

theorem a607 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0015.g607 ⟨a606, a599, a592, trivial, trivial, trivial, a588, trivial⟩

theorem a608 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g608 ⟨a607, trivial, trivial⟩

theorem a609 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g609 ⟨trivial, a608, trivial⟩

theorem a610 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g610 ⟨trivial, trivial, trivial, trivial⟩

theorem a611 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0015.g611 ⟨a610, trivial⟩

theorem a612 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g612 ⟨trivial, a611, trivial⟩

theorem a613 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0015.g613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a612, trivial⟩

theorem a614 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g614 ⟨a613, trivial, trivial⟩

theorem a615 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g615 ⟨trivial, trivial, trivial, trivial⟩

theorem a616 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0015.g616 ⟨trivial, trivial, a615, trivial⟩

theorem a617 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g617 ⟨trivial, trivial, trivial, trivial⟩

theorem a618 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0015.g618 ⟨trivial, trivial, a617, trivial⟩

theorem a619 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a620 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g620 ⟨a619, trivial, trivial⟩

theorem a621 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g621 ⟨trivial, a620, trivial⟩

theorem a622 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g622 ⟨trivial, a621, trivial⟩

theorem a623 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g623 ⟨trivial, a622, trivial⟩

theorem a624 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g624 ⟨trivial, trivial, trivial, trivial⟩

theorem a625 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g625 ⟨trivial, a624, trivial⟩

theorem a626 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g626 ⟨trivial, a625, trivial⟩

theorem a627 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0015.g627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a626, trivial⟩

theorem a628 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0015.g628 ⟨a627, a623, trivial, trivial⟩

theorem a629 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g629 ⟨trivial, a628, trivial⟩

theorem a630 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a631 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g631 ⟨trivial, a630, trivial⟩

theorem a632 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g632 ⟨trivial, a631, trivial⟩

theorem a633 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g633 ⟨trivial, a632, trivial⟩

theorem a634 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0015.g634 ⟨trivial, a633, trivial, trivial, trivial⟩

theorem a635 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g635 ⟨trivial, a634, trivial⟩

theorem a636 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 383 Block0015.g636 ⟨trivial, a635, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a637 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0015.g637 ⟨a636, a629, a618, a616, trivial, trivial, a614, trivial⟩

theorem a638 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0015.g638 ⟨a637, a609, trivial, trivial⟩

theorem a639 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g639 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
