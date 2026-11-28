module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0012
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0013
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0014
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0015
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Join0002

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6

theorem a480 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0012.g480 ⟨trivial, trivial, trivial⟩

theorem a481 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0012.g481 ⟨trivial, a480, trivial⟩

theorem a482 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0012.g482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a483 : GoodAt (mkPar 12 6) tab12 [0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0012.g483 ⟨a482, a481, trivial, trivial⟩

theorem a484 : GoodAt (mkPar 12 6) tab12 [5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0012.g484 ⟨trivial, a483, trivial⟩

theorem a485 : GoodAt (mkPar 12 6) tab12 [0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0012.g485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a486 : GoodAt (mkPar 12 6) tab12 [0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0012.g486 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a487 : GoodAt (mkPar 12 6) tab12 [7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0012.g487 ⟨trivial, a486, trivial⟩

theorem a488 : GoodAt (mkPar 12 6) tab12 [8, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block0012.g488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a489 : GoodAt (mkPar 12 6) tab12 [6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 126 Block0012.g489 ⟨a488, a487, trivial, trivial, trivial, trivial, trivial, trivial, a485, trivial⟩

theorem a490 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0012.g490 ⟨a489, a484, trivial, trivial, trivial, trivial, a479, trivial⟩

theorem a491 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0012.g491 ⟨a490, a471, trivial, trivial, a457, trivial⟩

theorem a492 : GoodAt (mkPar 12 6) tab12 [0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0012.g492 ⟨a491, a439, trivial⟩

theorem a493 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0012.g493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a494 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0012.g494 ⟨a493, trivial, trivial⟩

theorem a495 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0012.g495 ⟨trivial, trivial, trivial, trivial⟩

theorem a496 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0012.g496 ⟨trivial, trivial, trivial⟩

theorem a497 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0012.g497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a498 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0012.g498 ⟨a497, a496, trivial, trivial, a495, trivial⟩

theorem a499 : GoodAt (mkPar 12 6) tab12 [0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0012.g499 ⟨a498, a494, trivial⟩

theorem a500 : GoodAt (mkPar 12 6) tab12 [1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0012.g500 ⟨trivial, a499, trivial⟩

theorem a501 : GoodAt (mkPar 12 6) tab12 [3, 1] :=
  good_split _ _ 300 _ 2 0 Block0012.g501 ⟨a500, a492, trivial⟩

theorem a502 : GoodAt (mkPar 12 6) tab12 [0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0012.g502 ⟨trivial, trivial, trivial⟩

theorem a503 : GoodAt (mkPar 12 6) tab12 [2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0012.g503 ⟨trivial, a502, trivial⟩

theorem a504 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0012.g504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a505 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0012.g505 ⟨a504, a503, trivial, trivial, trivial⟩

theorem a506 : GoodAt (mkPar 12 6) tab12 [0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0012.g506 ⟨a505, trivial, trivial⟩

theorem a507 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0012.g507 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a508 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0012.g508 ⟨a507, trivial, trivial⟩

theorem a509 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0012.g509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a510 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0012.g510 ⟨a509, trivial, trivial, trivial⟩

theorem a511 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0012.g511 ⟨trivial, trivial, trivial⟩

theorem a512 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0012.g512 ⟨trivial, a511, trivial⟩

theorem a513 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0012.g513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a514 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0012.g514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a513, trivial⟩

theorem a515 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0012.g515 ⟨a514, a512, trivial, trivial, a510, trivial⟩

theorem a516 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0012.g516 ⟨a515, a508, trivial⟩

theorem a517 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0012.g517 ⟨trivial, a516, trivial⟩

theorem a518 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0012.g518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a519 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0012.g519 ⟨a518, trivial, trivial⟩

theorem a520 : GoodAt (mkPar 12 6) tab12 [3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0013.g520 ⟨trivial, trivial, trivial, trivial⟩

theorem a521 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0013.g521 ⟨trivial, trivial, trivial⟩

theorem a522 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0013.g522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a523 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0013.g523 ⟨a522, a521, trivial, trivial⟩

theorem a524 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0013.g524 ⟨trivial, a523, trivial⟩

theorem a525 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0013.g525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a526 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0013.g526 ⟨trivial, a525, trivial⟩

theorem a527 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block0013.g527 ⟨trivial, a526, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a528 : GoodAt (mkPar 12 6) tab12 [2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0013.g528 ⟨a527, a524, a520, trivial, trivial, a519, trivial⟩

theorem a529 : GoodAt (mkPar 12 6) tab12 [0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0013.g529 ⟨a528, a517, a506, trivial⟩

theorem a530 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0013.g530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a531 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0013.g531 ⟨a530, trivial, trivial⟩

theorem a532 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0013.g532 ⟨trivial, trivial, trivial, trivial⟩

theorem a533 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0013.g533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a534 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0013.g534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a533, trivial⟩

theorem a535 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0013.g535 ⟨a534, trivial, trivial, trivial, a532, trivial⟩

theorem a536 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0013.g536 ⟨a535, a531, trivial⟩

theorem a537 : GoodAt (mkPar 12 6) tab12 [2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0013.g537 ⟨trivial, trivial, trivial, trivial⟩

theorem a538 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0013.g538 ⟨a537, trivial, a536, trivial⟩

theorem a539 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0013.g539 ⟨trivial, trivial, trivial⟩

theorem a540 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0013.g540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a541 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0013.g541 ⟨a540, trivial, trivial, trivial, a539, trivial⟩

theorem a542 : GoodAt (mkPar 12 6) tab12 [0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0013.g542 ⟨a541, trivial, trivial⟩

theorem a543 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0013.g543 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a544 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0013.g544 ⟨a543, trivial, trivial⟩

theorem a545 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0013.g545 ⟨trivial, trivial, trivial, trivial⟩

theorem a546 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0013.g546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a547 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0013.g547 ⟨a546, trivial, trivial, trivial, a545, trivial⟩

theorem a548 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0013.g548 ⟨a547, a544, trivial⟩

theorem a549 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0013.g549 ⟨trivial, a548, trivial⟩

theorem a550 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0013.g550 ⟨trivial, trivial, trivial⟩

theorem a551 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0013.g551 ⟨trivial, a550, trivial⟩

theorem a552 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0013.g552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a553 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0013.g553 ⟨a552, a551, trivial, trivial⟩

theorem a554 : GoodAt (mkPar 12 6) tab12 [1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0013.g554 ⟨trivial, trivial, trivial⟩

theorem a555 : GoodAt (mkPar 12 6) tab12 [3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0013.g555 ⟨trivial, a554, trivial, trivial⟩

theorem a556 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0013.g556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a557 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0013.g557 ⟨a556, trivial, trivial, trivial⟩

theorem a558 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0013.g558 ⟨trivial, a557, trivial⟩

theorem a559 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0013.g559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a560 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0014.g560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a561 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0014.g561 ⟨trivial, a560, trivial⟩

theorem a562 : GoodAt (mkPar 12 6) tab12 [7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block0014.g562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a563 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0014.g563 ⟨a562, a561, trivial, trivial, trivial, trivial, trivial, a559, trivial⟩

theorem a564 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0014.g564 ⟨a563, a558, a555, trivial, trivial, a553, trivial⟩

theorem a565 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0014.g565 ⟨a564, a549, a542, trivial⟩

theorem a566 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0014.g566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a567 : GoodAt (mkPar 12 6) tab12 [0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0014.g567 ⟨a566, trivial, trivial, trivial⟩

theorem a568 : GoodAt (mkPar 12 6) tab12 [1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0014.g568 ⟨trivial, a567, trivial⟩

theorem a569 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0014.g569 ⟨a568, a565, trivial⟩

theorem a570 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0014.g570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a571 : GoodAt (mkPar 12 6) tab12 [0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0014.g571 ⟨a570, trivial, trivial⟩

theorem a572 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0014.g572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a573 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0014.g573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a574 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0014.g574 ⟨a573, trivial, trivial⟩

theorem a575 : GoodAt (mkPar 12 6) tab12 [2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0014.g575 ⟨trivial, a574, trivial⟩

theorem a576 : GoodAt (mkPar 12 6) tab12 [7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block0014.g576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a577 : GoodAt (mkPar 12 6) tab12 [3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block0014.g577 ⟨a576, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a578 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0014.g578 ⟨a577, a575, a572, a571, trivial⟩

theorem a579 : GoodAt (mkPar 12 6) tab12 [3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0014.g579 ⟨trivial, trivial, trivial, trivial⟩

theorem a580 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0014.g580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a581 : GoodAt (mkPar 12 6) tab12 [0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0014.g581 ⟨a580, trivial, trivial, trivial⟩

theorem a582 : GoodAt (mkPar 12 6) tab12 [4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0014.g582 ⟨trivial, trivial, a581, trivial⟩

theorem a583 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0014.g583 ⟨trivial, trivial, trivial⟩

theorem a584 : GoodAt (mkPar 12 6) tab12 [2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0014.g584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a585 : GoodAt (mkPar 12 6) tab12 [0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0014.g585 ⟨a584, a583, trivial, trivial⟩

theorem a586 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0014.g586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a587 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0014.g587 ⟨a586, trivial, trivial, trivial⟩

theorem a588 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0014.g588 ⟨trivial, a587, trivial⟩

theorem a589 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0014.g589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a590 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0014.g590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a591 : GoodAt (mkPar 12 6) tab12 [5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0014.g591 ⟨trivial, a590, trivial⟩

theorem a592 : GoodAt (mkPar 12 6) tab12 [6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0014.g592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a593 : GoodAt (mkPar 12 6) tab12 [3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0014.g593 ⟨a592, a591, trivial, trivial, trivial, trivial, a589, trivial⟩

theorem a594 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0014.g594 ⟨a593, a588, trivial, a585, trivial⟩

theorem a595 : GoodAt (mkPar 12 6) tab12 [1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0014.g595 ⟨trivial, trivial, trivial⟩

theorem a596 : GoodAt (mkPar 12 6) tab12 [5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0014.g596 ⟨a595, a594, trivial⟩

theorem a597 : GoodAt (mkPar 12 6) tab12 [0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0014.g597 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a598 : GoodAt (mkPar 12 6) tab12 [0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0014.g598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a599 : GoodAt (mkPar 12 6) tab12 [6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0014.g599 ⟨trivial, trivial, a598, trivial⟩

theorem a600 : GoodAt (mkPar 12 6) tab12 [3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0015.g600 ⟨trivial, trivial, trivial⟩

theorem a601 : GoodAt (mkPar 12 6) tab12 [0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0015.g601 ⟨trivial, a600, trivial, trivial, trivial, trivial⟩

theorem a602 : GoodAt (mkPar 12 6) tab12 [7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0015.g602 ⟨trivial, a601, trivial⟩

theorem a603 : GoodAt (mkPar 12 6) tab12 [0, 9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0015.g603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a604 : GoodAt (mkPar 12 6) tab12 [9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0015.g604 ⟨trivial, a603, trivial⟩

theorem a605 : GoodAt (mkPar 12 6) tab12 [8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 1535 Block0015.g605 ⟨trivial, a604, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a606 : GoodAt (mkPar 12 6) tab12 [6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 62 Block0015.g606 ⟨a605, a602, a599, trivial, trivial, trivial, trivial, trivial, a597, trivial⟩

theorem a607 : GoodAt (mkPar 12 6) tab12 [3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0015.g607 ⟨a606, a596, a582, a579, trivial, trivial, a578, trivial⟩

theorem a608 : GoodAt (mkPar 12 6) tab12 [0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0015.g608 ⟨a607, a569, a538, a529, trivial⟩

theorem a609 : GoodAt (mkPar 12 6) tab12 [1, 1, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0015.g609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a610 : GoodAt (mkPar 12 6) tab12 [1, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0015.g610 ⟨a609, trivial, trivial⟩

theorem a611 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0015.g611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a612 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0015.g612 ⟨a611, trivial, trivial, trivial, trivial⟩

theorem a613 : GoodAt (mkPar 12 6) tab12 [0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0015.g613 ⟨a612, trivial, trivial⟩

theorem a614 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0015.g614 ⟨trivial, trivial, trivial, trivial⟩

theorem a615 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0015.g615 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a616 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0015.g616 ⟨a615, trivial, trivial⟩

theorem a617 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0015.g617 ⟨trivial, a616, trivial⟩

theorem a618 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0015.g618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a619 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0015.g619 ⟨a618, a617, trivial, trivial, a614, trivial⟩

theorem a620 : GoodAt (mkPar 12 6) tab12 [0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0015.g620 ⟨a619, a613, trivial⟩

theorem a621 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0015.g621 ⟨trivial, trivial, trivial⟩

theorem a622 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0015.g622 ⟨trivial, a621, trivial⟩

theorem a623 : GoodAt (mkPar 12 6) tab12 [0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0015.g623 ⟨a622, a620, trivial⟩

theorem a624 : GoodAt (mkPar 12 6) tab12 [1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0015.g624 ⟨trivial, trivial, trivial⟩

theorem a625 : GoodAt (mkPar 12 6) tab12 [1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0015.g625 ⟨trivial, a624, trivial, trivial⟩

theorem a626 : GoodAt (mkPar 12 6) tab12 [4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0015.g626 ⟨a625, a623, trivial⟩

theorem a627 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0015.g627 ⟨trivial, trivial, trivial⟩

theorem a628 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0015.g628 ⟨trivial, trivial, trivial⟩

theorem a629 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0015.g629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a630 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0015.g630 ⟨a629, a628, trivial, trivial, a627, trivial⟩

theorem a631 : GoodAt (mkPar 12 6) tab12 [0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0015.g631 ⟨a630, trivial, trivial⟩

theorem a632 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0015.g632 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a633 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0015.g633 ⟨a632, trivial, trivial⟩

theorem a634 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0015.g634 ⟨trivial, trivial, trivial, trivial⟩

theorem a635 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0015.g635 ⟨trivial, trivial, trivial⟩

theorem a636 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0015.g636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a637 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0015.g637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a636, trivial⟩

theorem a638 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0015.g638 ⟨a637, a635, trivial, trivial, a634, trivial⟩

theorem a639 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0015.g639 ⟨a638, a633, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6
