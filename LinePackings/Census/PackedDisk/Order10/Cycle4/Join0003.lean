module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0012
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0013
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0014
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0015
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0002

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a480 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a481 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g481 ⟨trivial, a480, trivial⟩

theorem a482 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a483 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0012.g483 ⟨a482, a481, trivial, trivial, trivial, trivial, a479, trivial⟩

theorem a484 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0012.g484 ⟨a483, a477, a472, a469, trivial, trivial, a467, trivial⟩

theorem a485 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0012.g485 ⟨a484, trivial, a460, trivial, trivial⟩

theorem a486 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g486 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a487 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g487 ⟨trivial, a486, trivial⟩

theorem a488 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0012.g488 ⟨a487, a485, trivial⟩

theorem a489 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0012.g489 ⟨trivial, trivial, trivial⟩

theorem a490 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a491 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g491 ⟨a490, trivial⟩

theorem a492 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0012.g492 ⟨trivial, trivial, a491, trivial⟩

theorem a493 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0012.g493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a492, trivial⟩

theorem a494 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 13 Block0012.g494 ⟨a493, trivial, trivial, a489, trivial, trivial⟩

theorem a495 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0012.g495 ⟨trivial, trivial, trivial, trivial⟩

theorem a496 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a497 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g497 ⟨trivial, a496, trivial⟩

theorem a498 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a499 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0012.g499 ⟨a498, trivial, a497, trivial⟩

theorem a500 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g500 ⟨trivial, a499, trivial⟩

theorem a501 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0012.g501 ⟨trivial, trivial, trivial⟩

theorem a502 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0012.g502 ⟨trivial, trivial, trivial, a501, trivial⟩

theorem a503 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a504 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g504 ⟨trivial, a503, trivial⟩

theorem a505 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0012.g505 ⟨trivial, a504, trivial, trivial, trivial, trivial, trivial, a502, trivial⟩

theorem a506 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0012.g506 ⟨a505, a500, trivial, a495, trivial, trivial⟩

theorem a507 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g507 ⟨trivial, a506, trivial⟩

theorem a508 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a509 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a510 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g510 ⟨trivial, a509, trivial⟩

theorem a511 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0012.g511 ⟨trivial, a510, trivial, trivial, trivial, trivial, trivial⟩

theorem a512 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g512 ⟨trivial, a511, trivial⟩

theorem a513 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0012.g513 ⟨trivial, a512, trivial, trivial, trivial, trivial, a508, trivial⟩

theorem a514 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0012.g514 ⟨a513, a507, trivial, trivial, trivial, trivial, a494, trivial⟩

theorem a515 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0012.g515 ⟨a514, a488, a457, trivial, trivial⟩

theorem a516 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0012.g516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a517 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0012.g517 ⟨a516, trivial, trivial, trivial, trivial⟩

theorem a518 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g518 ⟨trivial, a517, trivial⟩

theorem a519 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0012.g519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a520 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0013.g520 ⟨a519, a518, trivial, trivial, trivial⟩

theorem a521 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g521 ⟨trivial, a520, trivial⟩

theorem a522 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0013.g522 ⟨a521, a515, trivial⟩

theorem a523 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g523 ⟨trivial, trivial, trivial, trivial⟩

theorem a524 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0013.g524 ⟨trivial, trivial, trivial, a523, trivial⟩

theorem a525 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a526 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0013.g526 ⟨a525, trivial, trivial, trivial⟩

theorem a527 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g527 ⟨trivial, trivial, a526, trivial⟩

theorem a528 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g528 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a529 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g529 ⟨trivial, trivial, a528, trivial⟩

theorem a530 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g530 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a531 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g531 ⟨trivial, a530, trivial⟩

theorem a532 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g532 ⟨trivial, trivial, a531, trivial⟩

theorem a533 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g533 ⟨trivial, trivial, trivial, trivial⟩

theorem a534 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g534 ⟨trivial, trivial, trivial, trivial⟩

theorem a535 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g535 ⟨trivial, a534, trivial⟩

theorem a536 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0013.g536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a537 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 30 Block0013.g537 ⟨a536, a535, a533, trivial, trivial, trivial, trivial, a532, trivial⟩

theorem a538 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0013.g538 ⟨a537, trivial, a529, trivial, trivial⟩

theorem a539 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g539 ⟨trivial, a538, trivial⟩

theorem a540 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a541 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0013.g541 ⟨a540, trivial, trivial, trivial, trivial, trivial⟩

theorem a542 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g542 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a543 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g543 ⟨trivial, trivial, trivial, trivial⟩

theorem a544 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g544 ⟨trivial, a543, trivial⟩

theorem a545 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0013.g545 ⟨trivial, a544, trivial, trivial, trivial, trivial⟩

theorem a546 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g546 ⟨trivial, a545, trivial⟩

theorem a547 : GoodAt (mkPar 10 4) tab10 [8, 4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0013.g547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a548 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 110 Block0013.g548 ⟨a547, a546, trivial, trivial, a542, trivial, trivial, trivial, a541, trivial⟩

theorem a549 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0013.g549 ⟨a548, a539, a527, a524, trivial, trivial⟩

theorem a550 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g550 ⟨trivial, trivial, trivial⟩

theorem a551 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a552 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g552 ⟨trivial, trivial, a551, trivial⟩

theorem a553 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g553 ⟨trivial, trivial, trivial, trivial⟩

theorem a554 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g554 ⟨trivial, trivial, trivial⟩

theorem a555 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g555 ⟨trivial, a554, trivial⟩

theorem a556 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0013.g556 ⟨trivial, a555, trivial, trivial⟩

theorem a557 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g557 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a558 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g558 ⟨trivial, a557, trivial⟩

theorem a559 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g559 ⟨trivial, trivial, a558, trivial⟩

theorem a560 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g560 ⟨trivial, trivial, trivial, trivial⟩

theorem a561 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g561 ⟨trivial, trivial, trivial, trivial⟩

theorem a562 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g562 ⟨trivial, a561, trivial⟩

theorem a563 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0014.g563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a564 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 30 Block0014.g564 ⟨a563, a562, a560, trivial, trivial, trivial, trivial, a559, trivial⟩

theorem a565 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0014.g565 ⟨a564, trivial, a556, a553, trivial, trivial⟩

theorem a566 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g566 ⟨trivial, a565, trivial⟩

theorem a567 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0014.g567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a568 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0014.g568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a569 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g569 ⟨trivial, a568, trivial⟩

theorem a570 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0014.g570 ⟨trivial, a569, trivial, trivial, trivial, trivial, trivial, a567, trivial⟩

theorem a571 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 3 Block0014.g571 ⟨a570, a566, a552, trivial, trivial, trivial⟩

theorem a572 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g572 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a573 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g573 ⟨trivial, a572, trivial⟩

theorem a574 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0014.g574 ⟨a573, a571, trivial⟩

theorem a575 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0014.g575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a576 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0014.g576 ⟨a575, trivial, trivial, trivial, trivial, trivial⟩

theorem a577 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g577 ⟨trivial, a576, trivial⟩

theorem a578 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0014.g578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a579 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0014.g579 ⟨a578, a577, trivial, trivial, trivial, trivial, trivial⟩

theorem a580 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0014.g580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a581 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g581 ⟨trivial, a580, trivial⟩

theorem a582 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0014.g582 ⟨trivial, a581, trivial, trivial, trivial, trivial, trivial⟩

theorem a583 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g583 ⟨trivial, a582, trivial⟩

theorem a584 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g584 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a585 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0014.g585 ⟨a584, a583, trivial, trivial, trivial, a579, trivial⟩

theorem a586 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0014.g586 ⟨a585, a574, a550, trivial, trivial, a549, trivial⟩

theorem a587 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0014.g587 ⟨a586, a522, trivial, trivial, a456, trivial⟩

theorem a588 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0014.g588 ⟨a587, a342, trivial⟩

theorem a589 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g589 ⟨trivial, trivial, trivial⟩

theorem a590 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g590 ⟨trivial, trivial, trivial⟩

theorem a591 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0014.g591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a592 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0014.g592 ⟨a591, trivial, a590, trivial⟩

theorem a593 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0014.g593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a594 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0014.g594 ⟨trivial, trivial, trivial, trivial, trivial, a593, trivial⟩

theorem a595 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0014.g595 ⟨a594, trivial, trivial, trivial, trivial, a592, trivial⟩

theorem a596 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0014.g596 ⟨a595, a589, trivial, trivial⟩

theorem a597 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0014.g597 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a598 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g598 ⟨trivial, a597, trivial⟩

theorem a599 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0014.g599 ⟨a598, trivial⟩

theorem a600 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a601 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g601 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a602 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g602 ⟨trivial, a601, trivial⟩

theorem a603 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0015.g603 ⟨trivial, a602, a600, trivial⟩

theorem a604 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0015.g604 ⟨a603, a599, a596, trivial⟩

theorem a605 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a606 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0015.g606 ⟨a605, trivial, trivial, trivial⟩

theorem a607 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g607 ⟨trivial, trivial, trivial, trivial⟩

theorem a608 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0015.g608 ⟨a607, trivial, a606, trivial⟩

theorem a609 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g609 ⟨trivial, trivial, trivial⟩

theorem a610 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a611 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0015.g611 ⟨a610, a609, a608, trivial⟩

theorem a612 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g612 ⟨trivial, trivial, trivial⟩

theorem a613 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g613 ⟨trivial, trivial, trivial, trivial⟩

theorem a614 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0015.g614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a615 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0015.g615 ⟨a614, trivial, trivial, trivial, a613, trivial⟩

theorem a616 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0015.g616 ⟨a615, trivial, a612, trivial⟩

theorem a617 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g617 ⟨trivial, trivial, trivial, trivial⟩

theorem a618 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a619 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0015.g619 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a620 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0015.g620 ⟨a619, trivial, trivial, trivial, a618, trivial⟩

theorem a621 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0015.g621 ⟨a620, trivial, a617, trivial⟩

theorem a622 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g622 ⟨trivial, a621, trivial⟩

theorem a623 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g623 ⟨trivial, trivial, trivial, trivial⟩

theorem a624 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0015.g624 ⟨a623, a622, a616, trivial⟩

theorem a625 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a626 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0015.g626 ⟨a625, trivial, trivial, trivial, trivial, trivial⟩

theorem a627 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a628 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0015.g628 ⟨a627, trivial, trivial, trivial, a626, trivial⟩

theorem a629 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a630 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0015.g630 ⟨a629, trivial, a628, trivial⟩

theorem a631 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0015.g631 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a632 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g632 ⟨trivial, a631, trivial⟩

theorem a633 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g633 ⟨trivial, a632, trivial⟩

theorem a634 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0015.g634 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a635 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0015.g635 ⟨trivial, trivial, a634, a633, trivial⟩

theorem a636 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0015.g636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a637 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0015.g637 ⟨trivial, trivial, trivial, a636, trivial⟩

theorem a638 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g638 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a639 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g639 ⟨trivial, a638, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
