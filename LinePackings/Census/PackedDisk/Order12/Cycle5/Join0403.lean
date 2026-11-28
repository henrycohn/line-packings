module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1612
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1613
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1614
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1615
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0401
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0402

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a64480 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1612.g64480 ⟨a64479, trivial, a64478, trivial⟩

theorem a64481 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1612.g64481 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64482 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1612.g64482 ⟨a64481, a64480, trivial⟩

theorem a64483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1612.g64483 ⟨trivial, trivial, trivial, trivial⟩

theorem a64484 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1612.g64484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64485 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1612.g64485 ⟨a64484, trivial, trivial, trivial, trivial, a64483, trivial⟩

theorem a64486 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1612.g64486 ⟨a64485, a64482, trivial⟩

theorem a64487 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1612.g64487 ⟨trivial, a64486, trivial⟩

theorem a64488 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1612.g64488 ⟨trivial, trivial, trivial⟩

theorem a64489 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1612.g64489 ⟨trivial, a64488, trivial⟩

theorem a64490 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1612.g64490 ⟨trivial, trivial, trivial⟩

theorem a64491 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1612.g64491 ⟨trivial, trivial, a64490, trivial⟩

theorem a64492 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1612.g64492 ⟨trivial, a64491, trivial⟩

theorem a64493 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1612.g64493 ⟨trivial, a64492, trivial, trivial, trivial, trivial, trivial, a64489, trivial⟩

theorem a64494 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1612.g64494 ⟨a64493, a64487, a64477, trivial, trivial⟩

theorem a64495 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1612.g64495 ⟨trivial, trivial, trivial, trivial⟩

theorem a64496 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1612.g64496 ⟨trivial, trivial, trivial⟩

theorem a64497 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1612.g64497 ⟨trivial, trivial, trivial⟩

theorem a64498 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1612.g64498 ⟨trivial, a64497, trivial⟩

theorem a64499 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1612.g64499 ⟨trivial, a64498, a64496, trivial⟩

theorem a64500 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1612.g64500 ⟨trivial, trivial, a64499, trivial⟩

theorem a64501 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1612.g64501 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64502 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1612.g64502 ⟨a64501, trivial, trivial, trivial⟩

theorem a64503 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1612.g64503 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64504 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1612.g64504 ⟨a64503, a64502, trivial⟩

theorem a64505 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1612.g64505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64506 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1612.g64506 ⟨a64505, a64504, trivial⟩

theorem a64507 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1612.g64507 ⟨trivial, a64506, trivial⟩

theorem a64508 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1612.g64508 ⟨trivial, trivial, trivial, trivial⟩

theorem a64509 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1612.g64509 ⟨trivial, trivial, trivial, trivial⟩

theorem a64510 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1612.g64510 ⟨trivial, a64509, trivial⟩

theorem a64511 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 175 Block1612.g64511 ⟨trivial, a64510, trivial, a64508, trivial, trivial, trivial, trivial, trivial⟩

theorem a64512 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1612.g64512 ⟨a64511, a64507, a64500, trivial, trivial⟩

theorem a64513 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1612.g64513 ⟨trivial, a64512, trivial⟩

theorem a64514 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1612.g64514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64515 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1612.g64515 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64516 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1612.g64516 ⟨trivial, a64515, trivial⟩

theorem a64517 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1612.g64517 ⟨trivial, a64516, trivial, trivial, trivial, trivial, a64514, trivial⟩

theorem a64518 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1612.g64518 ⟨a64517, a64513, a64495, a64494, trivial⟩

theorem a64519 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1612.g64519 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64520 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64520 ⟨trivial, a64519, trivial⟩

theorem a64521 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1613.g64521 ⟨a64520, a64518, trivial⟩

theorem a64522 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1613.g64522 ⟨trivial, trivial, trivial⟩

theorem a64523 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64523 ⟨trivial, a64522, trivial⟩

theorem a64524 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64524 ⟨trivial, a64523, trivial⟩

theorem a64525 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1613.g64525 ⟨trivial, a64524, trivial, trivial, trivial⟩

theorem a64526 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1613.g64526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64527 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64527 ⟨trivial, a64526, trivial⟩

theorem a64528 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1613.g64528 ⟨trivial, a64527, trivial, trivial, a64525, trivial⟩

theorem a64529 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1613.g64529 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64530 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1613.g64530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64531 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1613.g64531 ⟨trivial, trivial, a64530, trivial⟩

theorem a64532 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1613.g64532 ⟨trivial, trivial, trivial⟩

theorem a64533 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64533 ⟨trivial, a64532, trivial⟩

theorem a64534 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64534 ⟨trivial, a64533, trivial⟩

theorem a64535 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1613.g64535 ⟨trivial, a64534, trivial, trivial, trivial, trivial⟩

theorem a64536 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1613.g64536 ⟨trivial, trivial, trivial⟩

theorem a64537 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1613.g64537 ⟨trivial, a64536, trivial, trivial, trivial, trivial⟩

theorem a64538 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64538 ⟨trivial, a64537, trivial⟩

theorem a64539 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1613.g64539 ⟨trivial, a64538, trivial, trivial, a64535, trivial⟩

theorem a64540 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64540 ⟨trivial, a64539, trivial⟩

theorem a64541 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1613.g64541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64542 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 30 Block1613.g64542 ⟨a64541, a64540, a64531, a64529, trivial, trivial, trivial, trivial, a64528, trivial⟩

theorem a64543 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1613.g64543 ⟨a64542, a64521, a64476, a64471, trivial, trivial, a64465, trivial⟩

theorem a64544 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1613.g64544 ⟨a64543, a64429, a64290, a64279, trivial⟩

theorem a64545 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1613.g64545 ⟨trivial, trivial, trivial, trivial⟩

theorem a64546 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1613.g64546 ⟨trivial, trivial, trivial⟩

theorem a64547 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64547 ⟨trivial, a64546, trivial⟩

theorem a64548 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64548 ⟨trivial, a64547, trivial⟩

theorem a64549 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1613.g64549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1613.g64550 ⟨a64549, a64548, trivial, trivial⟩

theorem a64551 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64551 ⟨trivial, a64550, trivial⟩

theorem a64552 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1613.g64552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64553 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1613.g64553 ⟨a64552, a64551, a64545, trivial⟩

theorem a64554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1613.g64554 ⟨trivial, trivial, trivial, trivial⟩

theorem a64555 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1613.g64555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64556 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1613.g64556 ⟨a64555, a64554, trivial, trivial⟩

theorem a64557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1613.g64557 ⟨trivial, trivial, a64556, trivial⟩

theorem a64558 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1613.g64558 ⟨trivial, a64557, trivial⟩

theorem a64559 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1613.g64559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64560 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1614.g64560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64561 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64561 ⟨trivial, a64560, trivial⟩

theorem a64562 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1614.g64562 ⟨trivial, a64561, trivial, trivial, trivial, trivial, a64559, trivial⟩

theorem a64563 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1614.g64563 ⟨a64562, a64558, trivial, a64553, trivial⟩

theorem a64564 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64564 ⟨trivial, a64563, trivial⟩

theorem a64565 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1614.g64565 ⟨a64564, a64544, trivial⟩

theorem a64566 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1614.g64566 ⟨trivial, trivial, trivial⟩

theorem a64567 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64567 ⟨trivial, a64566, trivial⟩

theorem a64568 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1614.g64568 ⟨trivial, a64567, trivial, trivial, trivial, trivial⟩

theorem a64569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1614.g64569 ⟨a64568, trivial, trivial, trivial⟩

theorem a64570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1614.g64570 ⟨trivial, trivial, trivial⟩

theorem a64571 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64571 ⟨trivial, a64570, trivial⟩

theorem a64572 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1614.g64572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64573 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1614.g64573 ⟨a64572, a64571, trivial, trivial⟩

theorem a64574 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1614.g64574 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64575 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1614.g64575 ⟨a64574, a64573, trivial⟩

theorem a64576 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1614.g64576 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64577 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1614.g64577 ⟨a64576, a64575, trivial⟩

theorem a64578 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64578 ⟨trivial, a64577, trivial⟩

theorem a64579 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1614.g64579 ⟨trivial, a64578, trivial, trivial⟩

theorem a64580 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1614.g64580 ⟨trivial, trivial, trivial, trivial⟩

theorem a64581 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64581 ⟨trivial, a64580, trivial⟩

theorem a64582 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1614.g64582 ⟨trivial, a64581, trivial, trivial⟩

theorem a64583 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 111 Block1614.g64583 ⟨trivial, trivial, a64582, trivial, trivial, trivial, trivial, trivial⟩

theorem a64584 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1614.g64584 ⟨a64583, a64579, trivial, trivial⟩

theorem a64585 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64585 ⟨trivial, a64584, trivial⟩

theorem a64586 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1614.g64586 ⟨trivial, trivial, trivial, trivial⟩

theorem a64587 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1614.g64587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64588 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64588 ⟨trivial, a64587, trivial⟩

theorem a64589 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1614.g64589 ⟨trivial, a64588, trivial, trivial, trivial, trivial, trivial, a64586, trivial⟩

theorem a64590 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1614.g64590 ⟨a64589, a64585, trivial, trivial, a64569, trivial⟩

theorem a64591 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1614.g64591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64592 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1614.g64592 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64593 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1614.g64593 ⟨trivial, trivial, a64592, trivial⟩

theorem a64594 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1614.g64594 ⟨trivial, trivial, trivial⟩

theorem a64595 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64595 ⟨trivial, a64594, trivial⟩

theorem a64596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1614.g64596 ⟨trivial, trivial, trivial⟩

theorem a64597 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1614.g64597 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64598 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1614.g64598 ⟨a64597, a64596, trivial⟩

theorem a64599 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1614.g64599 ⟨trivial, a64598, trivial⟩

theorem a64600 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64600 ⟨trivial, a64599, trivial⟩

theorem a64601 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1615.g64601 ⟨trivial, a64600, a64595, trivial⟩

theorem a64602 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1615.g64602 ⟨trivial, trivial, trivial, trivial⟩

theorem a64603 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 111 Block1615.g64603 ⟨trivial, trivial, a64602, trivial, trivial, trivial, trivial, trivial⟩

theorem a64604 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1615.g64604 ⟨a64603, a64601, trivial, trivial⟩

theorem a64605 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1615.g64605 ⟨trivial, trivial, trivial, trivial⟩

theorem a64606 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1615.g64606 ⟨trivial, trivial, trivial⟩

theorem a64607 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64607 ⟨trivial, a64606, trivial⟩

theorem a64608 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1615.g64608 ⟨trivial, a64607, trivial, trivial⟩

theorem a64609 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64609 ⟨trivial, a64608, trivial⟩

theorem a64610 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1615.g64610 ⟨trivial, a64609, a64605, trivial⟩

theorem a64611 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1615.g64611 ⟨trivial, trivial, trivial⟩

theorem a64612 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64612 ⟨trivial, a64611, trivial⟩

theorem a64613 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64613 ⟨trivial, a64612, trivial⟩

theorem a64614 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1615.g64614 ⟨trivial, a64613, trivial, trivial⟩

theorem a64615 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1615.g64615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64616 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1615.g64616 ⟨a64615, a64614, trivial, trivial⟩

theorem a64617 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64617 ⟨trivial, a64616, trivial⟩

theorem a64618 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1615.g64618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64619 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1615.g64619 ⟨a64618, a64617, a64610, trivial, a64604, trivial⟩

theorem a64620 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64620 ⟨trivial, a64619, trivial⟩

theorem a64621 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1615.g64621 ⟨trivial, trivial, trivial, trivial⟩

theorem a64622 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1615.g64622 ⟨trivial, trivial, trivial, trivial, trivial, a64621, trivial⟩

theorem a64623 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1615.g64623 ⟨trivial, trivial, trivial, trivial⟩

theorem a64624 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64624 ⟨trivial, a64623, trivial⟩

theorem a64625 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64625 ⟨trivial, a64624, trivial⟩

theorem a64626 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64626 ⟨trivial, a64625, trivial⟩

theorem a64627 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1615.g64627 ⟨trivial, a64626, trivial, trivial, trivial⟩

theorem a64628 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1615.g64628 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64629 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64629 ⟨trivial, a64628, trivial⟩

theorem a64630 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1615.g64630 ⟨trivial, a64629, trivial, trivial, trivial, a64627, trivial⟩

theorem a64631 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64631 ⟨trivial, a64630, trivial⟩

theorem a64632 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1615.g64632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64633 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 126 Block1615.g64633 ⟨a64632, a64631, trivial, trivial, trivial, trivial, trivial, trivial, a64622, trivial⟩

theorem a64634 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 2 Block1615.g64634 ⟨a64633, a64620, a64593, a64591, trivial, a64590, trivial⟩

theorem a64635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1615.g64635 ⟨trivial, trivial, trivial⟩

theorem a64636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1615.g64636 ⟨trivial, trivial, a64635, trivial⟩

theorem a64637 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1615.g64637 ⟨trivial, trivial, trivial⟩

theorem a64638 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1615.g64638 ⟨trivial, a64637, trivial⟩

theorem a64639 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1615.g64639 ⟨trivial, a64638, a64636, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
