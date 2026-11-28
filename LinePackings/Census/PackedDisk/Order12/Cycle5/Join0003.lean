module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0012
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0013
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0014
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0015
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0002

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a481 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g481 ⟨trivial, a480, trivial⟩

theorem a482 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a483 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0012.g483 ⟨a482, a481, a479, trivial⟩

theorem a484 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a485 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0012.g485 ⟨trivial, trivial, trivial, trivial, a484, trivial⟩

theorem a486 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0012.g486 ⟨a485, a483, trivial⟩

theorem a487 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g487 ⟨trivial, a486, trivial⟩

theorem a488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0012.g489 ⟨trivial, trivial, trivial, trivial, trivial, a488, trivial⟩

theorem a490 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0012.g490 ⟨trivial, trivial, a489, trivial⟩

theorem a491 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0012.g491 ⟨trivial, trivial, trivial, trivial⟩

theorem a492 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g492 ⟨trivial, a491, trivial⟩

theorem a493 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a494 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0012.g494 ⟨a493, a492, trivial, a490, trivial⟩

theorem a495 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a496 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a497 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0012.g497 ⟨trivial, trivial, trivial, a496, trivial⟩

theorem a498 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a499 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g499 ⟨trivial, a498, trivial⟩

theorem a500 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0012.g500 ⟨trivial, a499, a497, trivial⟩

theorem a501 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g501 ⟨trivial, a500, trivial⟩

theorem a502 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g502 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a503 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0012.g503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a502, trivial⟩

theorem a504 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0012.g504 ⟨a503, a501, trivial, a495, trivial, trivial, trivial, a494, trivial⟩

theorem a505 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0012.g505 ⟨a504, a487, a477, a473, trivial, trivial, a468, trivial⟩

theorem a506 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0012.g506 ⟨a505, a449, trivial, trivial⟩

theorem a507 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0012.g507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a508 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0012.g508 ⟨a507, trivial, trivial, trivial⟩

theorem a509 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g509 ⟨trivial, a508, trivial⟩

theorem a510 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0012.g510 ⟨a509, a506, trivial⟩

theorem a511 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g511 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a512 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g512 ⟨trivial, a511, trivial⟩

theorem a513 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g513 ⟨trivial, a512, trivial⟩

theorem a514 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g514 ⟨trivial, a513, trivial⟩

theorem a515 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0012.g515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a516 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0012.g516 ⟨a515, trivial, trivial, trivial, a514, trivial⟩

theorem a517 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0012.g517 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a518 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g518 ⟨trivial, a517, trivial⟩

theorem a519 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0012.g519 ⟨trivial, a518, trivial⟩

theorem a520 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g520 ⟨trivial, a519, trivial⟩

theorem a521 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g521 ⟨trivial, a520, trivial⟩

theorem a522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a523 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g523 ⟨trivial, a522, trivial⟩

theorem a524 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g524 ⟨trivial, a523, trivial⟩

theorem a525 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g525 ⟨trivial, a524, trivial⟩

theorem a526 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0013.g526 ⟨trivial, trivial, trivial, trivial, trivial, a525, trivial⟩

theorem a527 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0013.g527 ⟨a526, a521, a516, trivial⟩

theorem a528 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0013.g528 ⟨trivial, trivial, trivial⟩

theorem a529 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g529 ⟨trivial, a528, trivial⟩

theorem a530 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g530 ⟨trivial, trivial, a529, trivial⟩

theorem a531 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0013.g532 ⟨a531, trivial, trivial, trivial, trivial⟩

theorem a533 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0013.g533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a534 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g534 ⟨trivial, a533, trivial⟩

theorem a535 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g535 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a536 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0013.g536 ⟨trivial, trivial, trivial, trivial, trivial, a535, trivial⟩

theorem a537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0013.g537 ⟨a536, a534, trivial, a532, trivial⟩

theorem a538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a539 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0013.g539 ⟨trivial, trivial, trivial, trivial, a538, trivial⟩

theorem a540 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0013.g540 ⟨a539, a537, trivial⟩

theorem a541 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g541 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a542 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a543 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g543 ⟨trivial, a542, trivial⟩

theorem a544 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0013.g544 ⟨trivial, a543, a541, trivial⟩

theorem a545 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0013.g545 ⟨trivial, trivial, trivial, trivial⟩

theorem a546 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g546 ⟨trivial, a545, trivial⟩

theorem a547 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a548 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0013.g548 ⟨a547, a546, trivial, trivial, trivial, a544, trivial⟩

theorem a549 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0013.g549 ⟨a548, trivial, a540, trivial⟩

theorem a550 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g550 ⟨trivial, a549, trivial⟩

theorem a551 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a552 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0013.g552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a553 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g553 ⟨trivial, a552, trivial⟩

theorem a554 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0013.g554 ⟨trivial, a553, trivial, trivial, a551, trivial⟩

theorem a555 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0013.g555 ⟨trivial, a554, trivial⟩

theorem a556 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0013.g556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a557 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0013.g557 ⟨a556, trivial, trivial, a555, trivial⟩

theorem a558 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0013.g558 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a559 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0013.g559 ⟨trivial, trivial, a558, trivial⟩

theorem a560 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g560 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a561 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g561 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0014.g562 ⟨trivial, trivial, trivial, trivial, a561, trivial⟩

theorem a563 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0014.g563 ⟨trivial, trivial, a562, trivial⟩

theorem a564 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g564 ⟨trivial, trivial, trivial, trivial⟩

theorem a565 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g565 ⟨trivial, a564, trivial⟩

theorem a566 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0014.g566 ⟨trivial, a565, trivial, a563, trivial⟩

theorem a567 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g567 ⟨trivial, a566, trivial⟩

theorem a568 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g568 ⟨trivial, trivial, trivial⟩

theorem a569 : GoodAt (mkPar 12 5) tab12 [0, 8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0014.g569 ⟨trivial, trivial, trivial, a568, trivial⟩

theorem a570 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0014.g570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a571 : GoodAt (mkPar 12 5) tab12 [8, 8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0014.g571 ⟨a570, trivial⟩

theorem a572 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0014.g572 ⟨a571, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a569, trivial⟩

theorem a573 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 102 Block0014.g573 ⟨a572, a567, trivial, trivial, a560, a559, trivial, trivial, a557, trivial⟩

theorem a574 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0014.g574 ⟨a573, a550, a530, a527, trivial, trivial⟩

theorem a575 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g575 ⟨trivial, trivial, trivial, trivial⟩

theorem a576 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0014.g576 ⟨a575, trivial, trivial⟩

theorem a577 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g577 ⟨trivial, trivial, trivial, trivial⟩

theorem a578 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0014.g578 ⟨a577, a576, trivial⟩

theorem a579 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0014.g579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a580 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0014.g580 ⟨trivial, trivial, trivial⟩

theorem a581 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0014.g581 ⟨trivial, trivial, a580, trivial⟩

theorem a582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g582 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a583 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0014.g583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a584 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0014.g584 ⟨a583, trivial, a582, trivial⟩

theorem a585 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0014.g585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a586 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0014.g586 ⟨trivial, trivial, trivial, trivial, trivial, a585, trivial⟩

theorem a587 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0014.g587 ⟨a586, trivial, a584, trivial⟩

theorem a588 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g588 ⟨trivial, a587, trivial⟩

theorem a589 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g589 ⟨trivial, trivial, trivial, trivial⟩

theorem a590 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0014.g590 ⟨trivial, trivial, trivial, a589, trivial⟩

theorem a591 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0014.g591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a592 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g592 ⟨trivial, a591, trivial⟩

theorem a593 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0014.g593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a594 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0014.g594 ⟨a593, a592, trivial, trivial, trivial, trivial, trivial, a590, trivial⟩

theorem a595 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0014.g595 ⟨a594, a588, a581, a579, trivial, trivial⟩

theorem a596 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0014.g596 ⟨trivial, a595, trivial⟩

theorem a597 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0014.g597 ⟨trivial, trivial, trivial, trivial⟩

theorem a598 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0014.g598 ⟨a597, a596, trivial⟩

theorem a599 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0014.g599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a600 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a601 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0015.g601 ⟨a600, trivial, trivial, a599, trivial⟩

theorem a602 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g602 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a603 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0015.g603 ⟨trivial, trivial, trivial, trivial, a602, trivial⟩

theorem a604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a605 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0015.g605 ⟨a604, a603, trivial⟩

theorem a606 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0015.g606 ⟨trivial, trivial, trivial, trivial⟩

theorem a607 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0015.g607 ⟨trivial, trivial, trivial, trivial, a606, trivial⟩

theorem a608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0015.g608 ⟨a607, a605, trivial⟩

theorem a609 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g609 ⟨trivial, a608, trivial⟩

theorem a610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a611 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g611 ⟨trivial, a610, trivial⟩

theorem a612 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0015.g612 ⟨trivial, trivial, a611, trivial⟩

theorem a613 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g613 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a614 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a615 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0015.g615 ⟨trivial, trivial, a614, trivial⟩

theorem a616 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0015.g616 ⟨trivial, trivial, a615, trivial⟩

theorem a617 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g617 ⟨trivial, a616, trivial⟩

theorem a618 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0015.g618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a619 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 54 Block0015.g619 ⟨a618, a617, trivial, trivial, a613, trivial, trivial, a612, trivial⟩

theorem a620 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0015.g620 ⟨a619, a609, a601, trivial, trivial⟩

theorem a621 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g621 ⟨trivial, a620, trivial⟩

theorem a622 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a623 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0015.g623 ⟨trivial, trivial, trivial, a622, trivial⟩

theorem a624 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0015.g624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0015.g625 ⟨trivial, trivial, trivial, trivial, a624, trivial⟩

theorem a626 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g626 ⟨trivial, a625, trivial⟩

theorem a627 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0015.g627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a628 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0015.g628 ⟨a627, trivial, trivial, a626, trivial⟩

theorem a629 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g629 ⟨trivial, a628, trivial⟩

theorem a630 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0015.g630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a631 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0015.g631 ⟨a630, trivial⟩

theorem a632 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0015.g632 ⟨trivial, trivial, trivial, a631, trivial⟩

theorem a633 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a634 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0015.g634 ⟨a633, trivial⟩

theorem a635 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0015.g635 ⟨a634, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a632, trivial⟩

theorem a636 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 13 Block0015.g636 ⟨a635, a629, trivial, trivial, a623, trivial, trivial⟩

theorem a637 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0015.g637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a638 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0015.g638 ⟨trivial, a637, trivial⟩

theorem a639 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0015.g639 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
