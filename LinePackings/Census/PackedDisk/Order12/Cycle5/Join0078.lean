module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0312
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0313
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0314
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0315
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0077

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a12480 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12480 ⟨trivial, a12479, trivial⟩

theorem a12481 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12481 ⟨trivial, a12480, trivial⟩

theorem a12482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0312.g12482 ⟨trivial, trivial, trivial⟩

theorem a12483 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0312.g12483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12484 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0312.g12484 ⟨a12483, trivial, trivial, a12482, trivial⟩

theorem a12485 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0312.g12485 ⟨a12484, a12481, trivial⟩

theorem a12486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0312.g12486 ⟨trivial, trivial, trivial, trivial⟩

theorem a12487 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0312.g12487 ⟨trivial, trivial, trivial, trivial, a12486, trivial⟩

theorem a12488 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0312.g12488 ⟨a12487, a12485, trivial⟩

theorem a12489 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12489 ⟨trivial, a12488, trivial⟩

theorem a12490 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0312.g12490 ⟨trivial, trivial, trivial, trivial⟩

theorem a12491 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0312.g12491 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12492 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0312.g12492 ⟨trivial, trivial, trivial⟩

theorem a12493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12493 ⟨trivial, a12492, trivial⟩

theorem a12494 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12494 ⟨trivial, a12493, trivial⟩

theorem a12495 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0312.g12495 ⟨trivial, trivial, a12494, trivial⟩

theorem a12496 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12496 ⟨trivial, a12495, trivial⟩

theorem a12497 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0312.g12497 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12498 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12498 ⟨trivial, a12497, trivial⟩

theorem a12499 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 767 Block0312.g12499 ⟨trivial, a12498, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12500 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0312.g12500 ⟨a12499, a12496, trivial, a12491, trivial, trivial, a12490, trivial⟩

theorem a12501 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0312.g12501 ⟨a12500, a12489, trivial, trivial⟩

theorem a12502 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0312.g12502 ⟨trivial, trivial, trivial, trivial⟩

theorem a12503 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0312.g12503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12504 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0312.g12504 ⟨a12503, trivial, trivial, trivial⟩

theorem a12505 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0312.g12505 ⟨a12504, trivial, trivial⟩

theorem a12506 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0312.g12506 ⟨trivial, trivial, trivial⟩

theorem a12507 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12507 ⟨trivial, a12506, trivial⟩

theorem a12508 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0312.g12508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12509 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0312.g12509 ⟨a12508, trivial, trivial, trivial, a12507, trivial⟩

theorem a12510 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0312.g12510 ⟨a12509, a12505, trivial⟩

theorem a12511 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0312.g12511 ⟨trivial, trivial, trivial, trivial⟩

theorem a12512 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0312.g12512 ⟨trivial, trivial, trivial, trivial, a12511, trivial⟩

theorem a12513 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0312.g12513 ⟨a12512, a12510, trivial⟩

theorem a12514 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12514 ⟨trivial, a12513, trivial⟩

theorem a12515 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0312.g12515 ⟨trivial, trivial, trivial, trivial⟩

theorem a12516 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0312.g12516 ⟨trivial, trivial, trivial⟩

theorem a12517 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0312.g12517 ⟨trivial, a12516, trivial⟩

theorem a12518 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0312.g12518 ⟨trivial, a12517, trivial, trivial⟩

theorem a12519 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0312.g12519 ⟨trivial, trivial, a12518, trivial⟩

theorem a12520 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12520 ⟨trivial, a12519, trivial⟩

theorem a12521 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0313.g12521 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12522 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12522 ⟨trivial, a12521, trivial⟩

theorem a12523 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0313.g12523 ⟨trivial, a12522, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12524 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0313.g12524 ⟨a12523, a12520, trivial, trivial, trivial, a12515, trivial⟩

theorem a12525 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0313.g12525 ⟨a12524, a12514, trivial, trivial⟩

theorem a12526 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12526 ⟨trivial, a12525, trivial⟩

theorem a12527 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0313.g12527 ⟨trivial, trivial, trivial⟩

theorem a12528 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0313.g12528 ⟨trivial, trivial, a12527, trivial⟩

theorem a12529 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12529 ⟨trivial, a12528, trivial⟩

theorem a12530 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0313.g12530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12531 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0313.g12531 ⟨a12530, a12529, trivial, trivial, trivial⟩

theorem a12532 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0313.g12532 ⟨trivial, trivial, trivial⟩

theorem a12533 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0313.g12533 ⟨trivial, trivial, a12532, trivial⟩

theorem a12534 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12534 ⟨trivial, a12533, trivial⟩

theorem a12535 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0313.g12535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12536 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0313.g12536 ⟨a12535, a12534, trivial, trivial, trivial⟩

theorem a12537 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12537 ⟨trivial, a12536, trivial⟩

theorem a12538 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0313.g12538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12539 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12539 ⟨trivial, a12538, trivial⟩

theorem a12540 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0313.g12540 ⟨trivial, a12539, trivial, trivial, trivial, trivial⟩

theorem a12541 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12541 ⟨trivial, a12540, trivial⟩

theorem a12542 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0313.g12542 ⟨trivial, a12541, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12543 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0313.g12543 ⟨a12542, a12537, trivial, trivial, trivial, trivial, trivial, a12531, trivial⟩

theorem a12544 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0313.g12544 ⟨a12543, a12526, a12502, trivial, trivial, a12501, trivial⟩

theorem a12545 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0313.g12545 ⟨a12544, a12474, a12436, trivial⟩

theorem a12546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0313.g12546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12547 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0313.g12547 ⟨a12546, trivial, trivial⟩

theorem a12548 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0313.g12548 ⟨trivial, trivial, trivial⟩

theorem a12549 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0313.g12549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12550 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0313.g12550 ⟨a12549, a12548, a12547, trivial⟩

theorem a12551 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12551 ⟨trivial, a12550, trivial⟩

theorem a12552 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0313.g12552 ⟨a12551, a12545, trivial⟩

theorem a12553 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0313.g12553 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0313.g12554 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12555 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0313.g12555 ⟨a12554, a12553, trivial⟩

theorem a12556 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0313.g12556 ⟨a12555, trivial⟩

theorem a12557 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12557 ⟨trivial, a12556, trivial⟩

theorem a12558 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0313.g12558 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12559 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0313.g12559 ⟨trivial, a12558, trivial⟩

theorem a12560 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0314.g12560 ⟨a12559, trivial⟩

theorem a12561 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0314.g12561 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12562 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0314.g12562 ⟨trivial, a12561, trivial⟩

theorem a12563 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0314.g12563 ⟨a12562, trivial⟩

theorem a12564 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0314.g12564 ⟨a12563, a12560, trivial, trivial, trivial⟩

theorem a12565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0314.g12565 ⟨a12564, a12557, trivial, trivial⟩

theorem a12566 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0314.g12566 ⟨trivial, trivial, trivial, trivial⟩

theorem a12567 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0314.g12567 ⟨trivial, a12566, trivial⟩

theorem a12568 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0314.g12568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0314.g12569 ⟨a12568, a12567, trivial, trivial, trivial, trivial⟩

theorem a12570 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0314.g12570 ⟨a12569, trivial⟩

theorem a12571 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0314.g12571 ⟨trivial, a12570, trivial⟩

theorem a12572 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0314.g12572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12573 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0314.g12573 ⟨a12572, trivial⟩

theorem a12574 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0314.g12574 ⟨trivial, a12573, trivial, trivial, trivial, trivial⟩

theorem a12575 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0314.g12575 ⟨a12574, a12571, trivial, trivial, trivial⟩

theorem a12576 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0314.g12576 ⟨a12575, a12565, trivial⟩

theorem a12577 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0314.g12577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12578 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0314.g12578 ⟨trivial, a12577, trivial⟩

theorem a12579 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0314.g12579 ⟨trivial, a12578, trivial, trivial, trivial⟩

theorem a12580 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0314.g12580 ⟨a12579, trivial⟩

theorem a12581 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0314.g12581 ⟨trivial, a12580, trivial⟩

theorem a12582 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0314.g12582 ⟨trivial, a12581, trivial, trivial, trivial, trivial, trivial⟩

theorem a12583 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0314.g12583 ⟨a12582, trivial, trivial, trivial⟩

theorem a12584 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0314.g12584 ⟨a12583, a12576, trivial⟩

theorem a12585 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0314.g12585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0314.g12586 ⟨a12585, trivial, trivial, trivial, trivial⟩

theorem a12587 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0314.g12587 ⟨a12586, a12584, trivial⟩

theorem a12588 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0314.g12588 ⟨trivial, trivial, trivial⟩

theorem a12589 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0314.g12589 ⟨trivial, trivial, a12588, trivial⟩

theorem a12590 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0314.g12590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12591 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0314.g12591 ⟨a12590, trivial, trivial, trivial, a12589, trivial⟩

theorem a12592 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0314.g12592 ⟨a12591, a12587, trivial⟩

theorem a12593 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0314.g12593 ⟨trivial, trivial, trivial⟩

theorem a12594 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0314.g12594 ⟨trivial, a12593, trivial⟩

theorem a12595 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0314.g12595 ⟨trivial, a12594, trivial⟩

theorem a12596 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0314.g12596 ⟨trivial, a12595, trivial⟩

theorem a12597 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0314.g12597 ⟨a12596, a12592, trivial⟩

theorem a12598 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0314.g12598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12599 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0314.g12599 ⟨trivial, trivial, trivial, a12598, trivial⟩

theorem a12600 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0315.g12600 ⟨a12599, trivial⟩

theorem a12601 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0315.g12601 ⟨trivial, a12600, trivial, trivial, trivial, trivial⟩

theorem a12602 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0315.g12602 ⟨a12601, trivial, trivial, trivial⟩

theorem a12603 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12603 ⟨trivial, a12602, trivial⟩

theorem a12604 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12604 ⟨trivial, a12603, trivial⟩

theorem a12605 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12605 ⟨trivial, a12604, trivial⟩

theorem a12606 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12606 ⟨trivial, a12605, trivial⟩

theorem a12607 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0315.g12607 ⟨trivial, trivial, trivial, trivial⟩

theorem a12608 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0315.g12608 ⟨a12607, trivial⟩

theorem a12609 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0315.g12609 ⟨trivial, a12608, trivial, trivial, trivial, trivial⟩

theorem a12610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0315.g12610 ⟨a12609, trivial, trivial, trivial⟩

theorem a12611 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12611 ⟨trivial, a12610, trivial⟩

theorem a12612 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12612 ⟨trivial, a12611, trivial⟩

theorem a12613 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12613 ⟨trivial, a12612, trivial⟩

theorem a12614 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0315.g12614 ⟨trivial, trivial, trivial⟩

theorem a12615 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12615 ⟨trivial, a12614, trivial⟩

theorem a12616 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0315.g12616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12617 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0315.g12617 ⟨a12616, a12615, a12613, trivial⟩

theorem a12618 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12618 ⟨trivial, a12617, trivial⟩

theorem a12619 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0315.g12619 ⟨trivial, trivial, trivial, trivial⟩

theorem a12620 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0315.g12620 ⟨trivial, trivial, trivial, a12619, trivial⟩

theorem a12621 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12621 ⟨trivial, a12620, trivial⟩

theorem a12622 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0315.g12622 ⟨trivial, a12621, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12623 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0315.g12623 ⟨a12622, a12618, trivial, trivial, trivial, a12606, trivial⟩

theorem a12624 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0315.g12624 ⟨a12623, a12597, trivial, trivial⟩

theorem a12625 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0315.g12625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12626 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0315.g12626 ⟨a12625, trivial, trivial⟩

theorem a12627 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0315.g12627 ⟨trivial, trivial, a12626, trivial⟩

theorem a12628 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0315.g12628 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12629 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12629 ⟨trivial, a12628, trivial⟩

theorem a12630 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0315.g12630 ⟨a12629, trivial⟩

theorem a12631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0315.g12631 ⟨a12630, trivial, trivial, trivial⟩

theorem a12632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0315.g12632 ⟨a12631, trivial, trivial⟩

theorem a12633 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12633 ⟨trivial, a12632, trivial⟩

theorem a12634 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0315.g12634 ⟨trivial, trivial, trivial, trivial⟩

theorem a12635 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0315.g12635 ⟨a12634, trivial⟩

theorem a12636 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0315.g12636 ⟨trivial, a12635, trivial⟩

theorem a12637 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0315.g12637 ⟨trivial, a12636, trivial, trivial, trivial, trivial, trivial⟩

theorem a12638 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0315.g12638 ⟨a12637, trivial, trivial, trivial⟩

theorem a12639 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0315.g12639 ⟨a12638, a12633, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
