module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0012
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0013
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0014
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0015
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0002

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a480 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0012.g480 ⟨a479, a477, trivial, trivial⟩

theorem a481 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0012.g481 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a482 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0012.g482 ⟨a481, a480, trivial⟩

theorem a483 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g483 ⟨a482, trivial⟩

theorem a484 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0012.g484 ⟨a483, a471, trivial⟩

theorem a485 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g485 ⟨a484, trivial⟩

theorem a486 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g486 ⟨a485, trivial⟩

theorem a487 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0012.g487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a488 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0012.g488 ⟨a487, trivial, trivial⟩

theorem a489 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0012.g489 ⟨trivial, trivial, trivial, trivial⟩

theorem a490 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0012.g490 ⟨trivial, trivial, trivial, trivial⟩

theorem a491 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0012.g491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a492 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0012.g492 ⟨a491, a490, trivial, trivial⟩

theorem a493 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a494 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0012.g494 ⟨a493, trivial, a492, trivial⟩

theorem a495 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g495 ⟨trivial, a494, trivial⟩

theorem a496 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a497 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g497 ⟨trivial, a496, trivial⟩

theorem a498 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0012.g498 ⟨trivial, a497, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a499 : GoodAt (mkPar 11 5) tab11 [0, 2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0012.g499 ⟨a498, a495, trivial, trivial, trivial⟩

theorem a500 : GoodAt (mkPar 11 5) tab11 [2, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g500 ⟨a499, trivial⟩

theorem a501 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a502 : GoodAt (mkPar 11 5) tab11 [3, 2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0012.g502 ⟨a501, trivial⟩

theorem a503 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0012.g503 ⟨a502, a500, trivial, a489, trivial⟩

theorem a504 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0012.g504 ⟨a503, trivial, a488, trivial⟩

theorem a505 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0012.g505 ⟨a504, trivial, trivial⟩

theorem a506 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0012.g506 ⟨a505, a486, trivial⟩

theorem a507 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0012.g507 ⟨trivial, trivial, trivial⟩

theorem a508 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0012.g508 ⟨trivial, trivial, trivial⟩

theorem a509 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g509 ⟨trivial, a508, trivial⟩

theorem a510 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0012.g510 ⟨trivial, a509, trivial, trivial⟩

theorem a511 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g511 ⟨trivial, a510, trivial⟩

theorem a512 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g512 ⟨trivial, a511, trivial⟩

theorem a513 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0012.g513 ⟨trivial, trivial, trivial, trivial⟩

theorem a514 : GoodAt (mkPar 11 5) tab11 [5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g514 ⟨trivial, a513, trivial⟩

theorem a515 : GoodAt (mkPar 11 5) tab11 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0012.g515 ⟨trivial, a514, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a516 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0012.g516 ⟨a515, a512, trivial, trivial, trivial, trivial, trivial⟩

theorem a517 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0012.g517 ⟨a516, trivial, trivial, a507, trivial⟩

theorem a518 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0012.g518 ⟨a517, trivial, trivial⟩

theorem a519 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a520 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0013.g520 ⟨a519, trivial, trivial, trivial⟩

theorem a521 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a522 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0013.g522 ⟨a521, trivial, trivial⟩

theorem a523 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g523 ⟨trivial, a522, trivial⟩

theorem a524 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a525 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0013.g525 ⟨a524, a523, trivial, trivial, a520, trivial⟩

theorem a526 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0013.g526 ⟨a525, a518, trivial⟩

theorem a527 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a528 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0013.g528 ⟨a527, trivial, trivial, trivial, trivial, trivial⟩

theorem a529 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0013.g529 ⟨a528, trivial, trivial⟩

theorem a530 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g530 ⟨trivial, trivial, trivial⟩

theorem a531 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a532 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0013.g532 ⟨a531, a530, a529, trivial⟩

theorem a533 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g533 ⟨trivial, trivial, trivial⟩

theorem a534 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g534 ⟨trivial, trivial, trivial⟩

theorem a535 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a536 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0013.g536 ⟨a535, a534, trivial, trivial, a533, trivial⟩

theorem a537 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0013.g537 ⟨a536, trivial, trivial⟩

theorem a538 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g538 ⟨trivial, trivial, trivial, trivial⟩

theorem a539 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a540 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0013.g540 ⟨a539, trivial, trivial, trivial, a538, trivial⟩

theorem a541 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0013.g541 ⟨a540, a537, trivial⟩

theorem a542 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g542 ⟨trivial, a541, trivial⟩

theorem a543 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g543 ⟨trivial, trivial, trivial⟩

theorem a544 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g544 ⟨trivial, trivial, trivial, trivial⟩

theorem a545 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g545 ⟨trivial, a544, trivial⟩

theorem a546 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0013.g546 ⟨trivial, a545, trivial, trivial, trivial, a543, trivial⟩

theorem a547 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0013.g547 ⟨a546, a542, trivial, trivial⟩

theorem a548 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a549 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g549 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a550 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g550 ⟨trivial, a549, trivial⟩

theorem a551 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0013.g551 ⟨trivial, a550, trivial, trivial, a548, trivial⟩

theorem a552 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0013.g552 ⟨a551, a547, trivial⟩

theorem a553 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g553 ⟨trivial, a552, trivial⟩

theorem a554 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g554 ⟨trivial, trivial, trivial⟩

theorem a555 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g555 ⟨trivial, a554, trivial⟩

theorem a556 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0013.g556 ⟨trivial, a555, trivial, trivial⟩

theorem a557 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g557 ⟨trivial, trivial, trivial⟩

theorem a558 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0013.g558 ⟨trivial, a557, trivial, a556, trivial⟩

theorem a559 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a560 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0014.g560 ⟨a559, trivial, trivial⟩

theorem a561 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0014.g561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a562 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0014.g562 ⟨a561, a560, trivial⟩

theorem a563 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g563 ⟨trivial, a562, trivial⟩

theorem a564 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0014.g564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a565 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0014.g565 ⟨a564, a563, trivial, trivial, trivial⟩

theorem a566 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g566 ⟨trivial, trivial, trivial⟩

theorem a567 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g567 ⟨trivial, a566, trivial⟩

theorem a568 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0014.g568 ⟨trivial, a567, trivial, trivial, trivial⟩

theorem a569 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g569 ⟨trivial, a568, trivial⟩

theorem a570 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0014.g570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a571 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0014.g571 ⟨a570, a569, a565, trivial⟩

theorem a572 : GoodAt (mkPar 11 5) tab11 [4, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g572 ⟨trivial, a571, trivial⟩

theorem a573 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g573 ⟨trivial, trivial, trivial, trivial⟩

theorem a574 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g574 ⟨trivial, a573, trivial⟩

theorem a575 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0014.g575 ⟨trivial, a574, trivial, trivial, trivial, trivial⟩

theorem a576 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g576 ⟨trivial, trivial, trivial, trivial⟩

theorem a577 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g577 ⟨trivial, a576, trivial⟩

theorem a578 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0014.g578 ⟨trivial, a577, trivial, trivial, trivial, trivial⟩

theorem a579 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g579 ⟨trivial, a578, trivial⟩

theorem a580 : GoodAt (mkPar 11 5) tab11 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0014.g580 ⟨trivial, a579, trivial, a575, trivial⟩

theorem a581 : GoodAt (mkPar 11 5) tab11 [4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0014.g581 ⟨a580, trivial⟩

theorem a582 : GoodAt (mkPar 11 5) tab11 [5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0014.g582 ⟨trivial, a581, trivial, trivial, trivial, trivial, trivial⟩

theorem a583 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0014.g583 ⟨a582, a572, trivial, trivial, trivial, a558, trivial⟩

theorem a584 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0014.g584 ⟨a583, a553, trivial, trivial, a532, trivial⟩

theorem a585 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0014.g585 ⟨a584, trivial, trivial, a526, trivial⟩

theorem a586 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0014.g586 ⟨a585, a506, trivial⟩

theorem a587 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g587 ⟨trivial, trivial, trivial⟩

theorem a588 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g588 ⟨trivial, trivial, trivial, trivial⟩

theorem a589 : GoodAt (mkPar 11 5) tab11 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g589 ⟨trivial, a588, trivial⟩

theorem a590 : GoodAt (mkPar 11 5) tab11 [1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0014.g590 ⟨a589, trivial⟩

theorem a591 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0014.g591 ⟨trivial, a590, trivial, trivial⟩

theorem a592 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g592 ⟨trivial, trivial, trivial⟩

theorem a593 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a594 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0014.g594 ⟨a593, a592, trivial⟩

theorem a595 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g595 ⟨trivial, a594, trivial⟩

theorem a596 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g596 ⟨trivial, trivial, trivial, trivial⟩

theorem a597 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0014.g597 ⟨trivial, trivial, a596, trivial⟩

theorem a598 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0014.g598 ⟨a597, trivial⟩

theorem a599 : GoodAt (mkPar 11 5) tab11 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0014.g599 ⟨trivial, a598, trivial, trivial, trivial, trivial, trivial⟩

theorem a600 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0015.g600 ⟨a599, a595, a591, trivial, a587, trivial⟩

theorem a601 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g601 ⟨a600, trivial, trivial⟩

theorem a602 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g602 ⟨a601, trivial, trivial⟩

theorem a603 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0015.g603 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a604 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g604 ⟨a603, trivial, trivial⟩

theorem a605 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g605 ⟨trivial, trivial, trivial⟩

theorem a606 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g606 ⟨trivial, trivial, trivial⟩

theorem a607 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0015.g607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a608 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0015.g608 ⟨a607, a606, trivial, trivial, trivial, trivial, trivial⟩

theorem a609 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0015.g609 ⟨a608, a605, trivial, trivial, a604, trivial⟩

theorem a610 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0015.g610 ⟨a609, a602, trivial⟩

theorem a611 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g611 ⟨trivial, trivial, trivial⟩

theorem a612 : GoodAt (mkPar 11 5) tab11 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0015.g612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a613 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0015.g613 ⟨a612, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a614 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0015.g614 ⟨a613, trivial, trivial, a611, trivial⟩

theorem a615 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g615 ⟨a614, trivial, trivial⟩

theorem a616 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g616 ⟨trivial, trivial, trivial, trivial⟩

theorem a617 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0015.g617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a618 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0015.g618 ⟨a617, trivial, trivial, trivial, a616, trivial⟩

theorem a619 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0015.g619 ⟨a618, a615, trivial⟩

theorem a620 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g620 ⟨trivial, a619, trivial⟩

theorem a621 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g621 ⟨trivial, trivial, trivial⟩

theorem a622 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0015.g622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a623 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0015.g623 ⟨a622, trivial, trivial, trivial, a621, trivial⟩

theorem a624 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g624 ⟨a623, trivial, trivial⟩

theorem a625 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g625 ⟨trivial, trivial, trivial⟩

theorem a626 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0015.g626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a627 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0015.g627 ⟨a626, a625, a624, trivial⟩

theorem a628 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0015.g628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a629 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0015.g629 ⟨a628, trivial, trivial, trivial, trivial, trivial⟩

theorem a630 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g630 ⟨a629, trivial, trivial⟩

theorem a631 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0015.g631 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a632 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0015.g632 ⟨a631, trivial, trivial⟩

theorem a633 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g633 ⟨trivial, a632, trivial⟩

theorem a634 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a635 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0015.g635 ⟨a634, a633, a630, trivial⟩

theorem a636 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g636 ⟨trivial, a635, trivial⟩

theorem a637 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0015.g637 ⟨trivial, trivial, trivial⟩

theorem a638 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g638 ⟨trivial, a637, trivial⟩

theorem a639 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g639 ⟨trivial, a638, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
