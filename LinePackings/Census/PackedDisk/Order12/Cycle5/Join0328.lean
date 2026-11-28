module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1312
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1313
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1314
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1315

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a52480 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1312.g52480 ⟨trivial, trivial, trivial⟩

theorem a52481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1312.g52481 ⟨trivial, trivial, trivial⟩

theorem a52482 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52482 ⟨trivial, a52481, trivial⟩

theorem a52483 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1312.g52483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1312.g52484 ⟨a52483, a52482, a52480, trivial⟩

theorem a52485 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52485 ⟨trivial, a52484, trivial⟩

theorem a52486 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1312.g52486 ⟨a52485, trivial⟩

theorem a52487 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1312.g52487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52488 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1312.g52488 ⟨a52487, trivial, trivial, trivial⟩

theorem a52489 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1312.g52489 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52490 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1312.g52490 ⟨a52489, trivial, trivial, trivial⟩

theorem a52491 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52491 ⟨trivial, a52490, trivial⟩

theorem a52492 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1312.g52492 ⟨trivial, a52491, a52488, trivial⟩

theorem a52493 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1312.g52493 ⟨a52492, a52486, trivial⟩

theorem a52494 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1312.g52494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52495 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1312.g52495 ⟨a52494, trivial, trivial, trivial, trivial⟩

theorem a52496 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52496 ⟨trivial, a52495, trivial⟩

theorem a52497 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1312.g52497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1312.g52498 ⟨a52497, a52496, trivial, trivial⟩

theorem a52499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52499 ⟨trivial, a52498, trivial⟩

theorem a52500 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1312.g52500 ⟨a52499, trivial⟩

theorem a52501 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1312.g52501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52502 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1312.g52502 ⟨a52501, trivial, trivial, trivial, trivial⟩

theorem a52503 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52503 ⟨trivial, a52502, trivial⟩

theorem a52504 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52504 ⟨trivial, a52503, trivial⟩

theorem a52505 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1312.g52505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52506 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1312.g52506 ⟨trivial, trivial, trivial, trivial, a52505, trivial⟩

theorem a52507 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1312.g52507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a52506, trivial⟩

theorem a52508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1312.g52508 ⟨a52507, a52504, trivial, trivial, trivial, trivial⟩

theorem a52509 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52509 ⟨trivial, a52508, trivial⟩

theorem a52510 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1312.g52510 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52511 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1312.g52511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52512 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52512 ⟨trivial, a52511, trivial⟩

theorem a52513 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1312.g52513 ⟨trivial, a52512, trivial, trivial, trivial, trivial, trivial, a52510, trivial⟩

theorem a52514 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1312.g52514 ⟨a52513, a52509, trivial, trivial⟩

theorem a52515 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1312.g52515 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52516 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52516 ⟨trivial, a52515, trivial⟩

theorem a52517 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1312.g52517 ⟨trivial, a52516, trivial, trivial, trivial⟩

theorem a52518 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1312.g52518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52519 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1312.g52519 ⟨trivial, a52518, trivial⟩

theorem a52520 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1313.g52520 ⟨trivial, a52519, trivial, trivial, trivial⟩

theorem a52521 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52521 ⟨trivial, a52520, trivial⟩

theorem a52522 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1313.g52522 ⟨trivial, a52521, trivial, trivial, a52517, trivial⟩

theorem a52523 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1313.g52523 ⟨a52522, a52514, trivial⟩

theorem a52524 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1313.g52524 ⟨a52523, trivial⟩

theorem a52525 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1313.g52525 ⟨trivial, trivial, trivial⟩

theorem a52526 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1313.g52526 ⟨trivial, a52525, trivial, trivial, trivial, trivial⟩

theorem a52527 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52527 ⟨trivial, a52526, trivial⟩

theorem a52528 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1313.g52528 ⟨trivial, a52527, trivial, trivial⟩

theorem a52529 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52529 ⟨trivial, a52528, trivial⟩

theorem a52530 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1313.g52530 ⟨a52529, trivial⟩

theorem a52531 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1313.g52531 ⟨a52530, a52524, a52500, trivial⟩

theorem a52532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1313.g52532 ⟨a52531, trivial⟩

theorem a52533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1313.g52533 ⟨a52532, trivial⟩

theorem a52534 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1313.g52534 ⟨trivial, trivial, trivial, trivial⟩

theorem a52535 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1313.g52535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52536 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1313.g52536 ⟨trivial, trivial, a52535, trivial⟩

theorem a52537 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1313.g52537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a52536, trivial⟩

theorem a52538 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1313.g52538 ⟨a52537, a52534, trivial, trivial, trivial⟩

theorem a52539 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52539 ⟨trivial, a52538, trivial⟩

theorem a52540 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1313.g52540 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52541 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1313.g52541 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52542 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52542 ⟨trivial, a52541, trivial⟩

theorem a52543 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52543 ⟨trivial, a52542, trivial⟩

theorem a52544 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1313.g52544 ⟨trivial, a52543, trivial, trivial, trivial, trivial⟩

theorem a52545 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52545 ⟨trivial, a52544, trivial⟩

theorem a52546 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1313.g52546 ⟨trivial, a52545, trivial, trivial, trivial, trivial, a52540, trivial⟩

theorem a52547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1313.g52547 ⟨a52546, a52539, trivial, trivial, trivial, trivial⟩

theorem a52548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1313.g52548 ⟨a52547, trivial, trivial⟩

theorem a52549 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1313.g52549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1313.g52550 ⟨a52549, trivial, trivial⟩

theorem a52551 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1313.g52551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52552 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52552 ⟨trivial, a52551, trivial⟩

theorem a52553 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1313.g52553 ⟨trivial, a52552, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1313.g52554 ⟨a52553, trivial, trivial, a52550, trivial⟩

theorem a52555 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1313.g52555 ⟨a52554, a52548, trivial⟩

theorem a52556 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1313.g52556 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52557 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1313.g52557 ⟨trivial, a52556, trivial⟩

theorem a52558 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1313.g52558 ⟨trivial, a52557, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52559 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1313.g52559 ⟨a52558, trivial, trivial⟩

theorem a52560 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1314.g52560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1314.g52561 ⟨a52560, trivial, trivial⟩

theorem a52562 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52562 ⟨trivial, a52561, trivial⟩

theorem a52563 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1314.g52563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52564 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1314.g52564 ⟨a52563, a52562, a52559, trivial⟩

theorem a52565 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1314.g52565 ⟨trivial, trivial, trivial⟩

theorem a52566 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1314.g52566 ⟨trivial, trivial, trivial, trivial⟩

theorem a52567 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1314.g52567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a52566, trivial⟩

theorem a52568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1314.g52568 ⟨a52567, a52565, trivial, trivial, trivial⟩

theorem a52569 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52569 ⟨trivial, a52568, trivial⟩

theorem a52570 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1314.g52570 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52571 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52571 ⟨trivial, a52570, trivial⟩

theorem a52572 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1314.g52572 ⟨trivial, a52571, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52573 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1314.g52573 ⟨a52572, a52569, trivial, trivial⟩

theorem a52574 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1314.g52574 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52575 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1314.g52575 ⟨a52574, a52573, trivial⟩

theorem a52576 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52576 ⟨trivial, a52575, trivial⟩

theorem a52577 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1314.g52577 ⟨trivial, trivial, trivial, trivial⟩

theorem a52578 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1314.g52578 ⟨trivial, trivial, trivial, a52577, trivial⟩

theorem a52579 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1314.g52579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52580 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52580 ⟨trivial, a52579, trivial⟩

theorem a52581 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1314.g52581 ⟨trivial, a52580, trivial, trivial, trivial⟩

theorem a52582 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1314.g52582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52583 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52583 ⟨trivial, a52582, trivial⟩

theorem a52584 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1314.g52584 ⟨trivial, a52583, a52581, trivial⟩

theorem a52585 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52585 ⟨trivial, a52584, trivial⟩

theorem a52586 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1314.g52586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52587 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1314.g52587 ⟨a52586, a52585, trivial, trivial, trivial, trivial, trivial, a52578, trivial⟩

theorem a52588 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1314.g52588 ⟨a52587, a52576, trivial, trivial, a52564, trivial⟩

theorem a52589 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1314.g52589 ⟨a52588, a52555, trivial⟩

theorem a52590 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1314.g52590 ⟨trivial, trivial, trivial⟩

theorem a52591 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52591 ⟨trivial, a52590, trivial⟩

theorem a52592 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1314.g52592 ⟨a52591, a52589, trivial⟩

theorem a52593 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1314.g52593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52594 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52594 ⟨trivial, a52593, trivial⟩

theorem a52595 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1314.g52595 ⟨trivial, a52594, trivial, trivial, trivial, trivial⟩

theorem a52596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1314.g52596 ⟨a52595, trivial, trivial⟩

theorem a52597 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1314.g52597 ⟨trivial, a52596, trivial⟩

theorem a52598 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1314.g52598 ⟨trivial, trivial, trivial⟩

theorem a52599 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1314.g52599 ⟨trivial, a52598, trivial, trivial⟩

theorem a52600 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52600 ⟨trivial, a52599, trivial⟩

theorem a52601 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52601 ⟨trivial, a52600, trivial⟩

theorem a52602 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1315.g52602 ⟨trivial, a52601, trivial, trivial, trivial, trivial⟩

theorem a52603 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1315.g52603 ⟨a52602, a52597, trivial⟩

theorem a52604 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1315.g52604 ⟨trivial, trivial, trivial⟩

theorem a52605 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52605 ⟨trivial, a52604, trivial⟩

theorem a52606 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1315.g52606 ⟨trivial, a52605, trivial, trivial⟩

theorem a52607 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1315.g52607 ⟨trivial, trivial, trivial, trivial⟩

theorem a52608 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1315.g52608 ⟨a52607, trivial⟩

theorem a52609 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1315.g52609 ⟨a52608, trivial, a52606, trivial⟩

theorem a52610 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1315.g52610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52611 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52611 ⟨trivial, a52610, trivial⟩

theorem a52612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1315.g52612 ⟨trivial, a52611, trivial, trivial, trivial, trivial, trivial⟩

theorem a52613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1315.g52613 ⟨a52612, trivial, trivial⟩

theorem a52614 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1315.g52614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52615 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1315.g52615 ⟨a52614, a52613, trivial⟩

theorem a52616 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1315.g52616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52617 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1315.g52617 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52618 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52618 ⟨trivial, a52617, trivial⟩

theorem a52619 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52619 ⟨trivial, a52618, trivial⟩

theorem a52620 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1315.g52620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52621 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52621 ⟨trivial, a52620, trivial⟩

theorem a52622 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1315.g52622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1315.g52623 ⟨a52622, a52621, a52619, trivial, trivial, trivial, trivial, a52616, trivial⟩

theorem a52624 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1315.g52624 ⟨a52623, trivial, trivial⟩

theorem a52625 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1315.g52625 ⟨trivial, trivial, trivial, trivial⟩

theorem a52626 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1315.g52626 ⟨trivial, trivial, trivial, trivial, a52625, trivial⟩

theorem a52627 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1315.g52627 ⟨a52626, a52624, trivial⟩

theorem a52628 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52628 ⟨trivial, a52627, trivial⟩

theorem a52629 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1315.g52629 ⟨trivial, trivial, trivial, trivial⟩

theorem a52630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1315.g52630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52631 ⟨trivial, a52630, trivial⟩

theorem a52632 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1315.g52632 ⟨trivial, a52631, trivial, trivial⟩

theorem a52633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1315.g52633 ⟨trivial, trivial, trivial, trivial⟩

theorem a52634 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52634 ⟨trivial, a52633, trivial⟩

theorem a52635 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1315.g52635 ⟨trivial, a52634, a52632, trivial⟩

theorem a52636 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52636 ⟨trivial, a52635, trivial⟩

theorem a52637 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1315.g52637 ⟨trivial, a52636, trivial, trivial, trivial, a52629, trivial⟩

theorem a52638 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1315.g52638 ⟨a52637, a52628, a52615, trivial⟩

theorem a52639 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1315.g52639 ⟨trivial, a52638, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
