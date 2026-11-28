module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0312
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0313
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0314
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0315
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0077

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a12480 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0312.g12480 ⟨trivial, a12479, trivial, trivial, trivial, a12477, trivial⟩

theorem a12481 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0312.g12481 ⟨a12480, a12476, trivial⟩

theorem a12482 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0312.g12482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12483 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0312.g12483 ⟨a12482, trivial, trivial, trivial, trivial⟩

theorem a12484 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0312.g12484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12485 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0312.g12485 ⟨a12484, a12483, trivial⟩

theorem a12486 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12486 ⟨trivial, a12485, trivial⟩

theorem a12487 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0312.g12487 ⟨trivial, trivial, trivial, trivial⟩

theorem a12488 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0312.g12488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12489 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12489 ⟨trivial, a12488, trivial⟩

theorem a12490 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0312.g12490 ⟨trivial, a12489, trivial, trivial⟩

theorem a12491 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12491 ⟨trivial, a12490, trivial⟩

theorem a12492 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0312.g12492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12493 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0312.g12493 ⟨a12492, a12491, trivial, trivial, trivial, a12487, trivial⟩

theorem a12494 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0312.g12494 ⟨a12493, a12486, a12481, trivial⟩

theorem a12495 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12495 ⟨trivial, a12494, trivial⟩

theorem a12496 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0312.g12496 ⟨trivial, trivial, trivial, trivial⟩

theorem a12497 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12497 ⟨trivial, a12496, trivial⟩

theorem a12498 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0312.g12498 ⟨trivial, trivial, trivial⟩

theorem a12499 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0312.g12499 ⟨trivial, a12498, a12497, trivial⟩

theorem a12500 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0312.g12500 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12501 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0312.g12501 ⟨trivial, trivial, trivial, trivial⟩

theorem a12502 : GoodAt (mkPar 10 4) tab10 [4, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0312.g12502 ⟨trivial, trivial, a12501, trivial⟩

theorem a12503 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0312.g12503 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12504 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12504 ⟨trivial, a12503, trivial⟩

theorem a12505 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0312.g12505 ⟨trivial, a12504, trivial, trivial⟩

theorem a12506 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0312.g12506 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12507 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12507 ⟨trivial, a12506, trivial⟩

theorem a12508 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0312.g12508 ⟨trivial, a12507, trivial, trivial⟩

theorem a12509 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12509 ⟨trivial, a12508, trivial⟩

theorem a12510 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0312.g12510 ⟨trivial, a12509, trivial, a12505, trivial⟩

theorem a12511 : GoodAt (mkPar 10 4) tab10 [5, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0312.g12511 ⟨trivial, a12510, trivial⟩

theorem a12512 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0312.g12512 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12513 : GoodAt (mkPar 10 4) tab10 [5, 6, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0312.g12513 ⟨a12512, trivial⟩

theorem a12514 : GoodAt (mkPar 10 4) tab10 [6, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block0312.g12514 ⟨a12513, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12515 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 10 Block0312.g12515 ⟨a12514, a12511, a12502, trivial, a12500, trivial, a12499, trivial⟩

theorem a12516 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0312.g12516 ⟨a12515, a12495, a12472, trivial, a12469, trivial⟩

theorem a12517 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0312.g12517 ⟨a12516, a12454, a12384, trivial⟩

theorem a12518 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0312.g12518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12519 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0312.g12519 ⟨a12518, trivial, trivial⟩

theorem a12520 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0313.g12520 ⟨a12519, trivial⟩

theorem a12521 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0313.g12521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12522 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0313.g12522 ⟨a12521, trivial, trivial, trivial⟩

theorem a12523 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0313.g12523 ⟨a12522, a12520, trivial⟩

theorem a12524 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0313.g12524 ⟨trivial, trivial, trivial, trivial⟩

theorem a12525 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0313.g12525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12526 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0313.g12526 ⟨a12525, trivial, trivial, trivial, a12524, trivial⟩

theorem a12527 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0313.g12527 ⟨a12526, a12523, trivial⟩

theorem a12528 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0313.g12528 ⟨trivial, trivial, trivial, trivial⟩

theorem a12529 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0313.g12529 ⟨a12528, trivial, a12527, trivial⟩

theorem a12530 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0313.g12530 ⟨trivial, trivial, trivial, trivial⟩

theorem a12531 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0313.g12531 ⟨trivial, trivial, a12530, trivial⟩

theorem a12532 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0313.g12532 ⟨trivial, trivial, trivial, trivial⟩

theorem a12533 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0313.g12533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12534 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0313.g12534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12535 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0313.g12535 ⟨trivial, a12534, trivial⟩

theorem a12536 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0313.g12536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12537 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0313.g12537 ⟨a12536, a12535, trivial, a12533, trivial⟩

theorem a12538 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0313.g12538 ⟨trivial, a12537, trivial⟩

theorem a12539 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0313.g12539 ⟨trivial, a12538, a12532, trivial⟩

theorem a12540 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0313.g12540 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12541 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0313.g12541 ⟨trivial, trivial, a12540, trivial⟩

theorem a12542 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0313.g12542 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12543 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0313.g12543 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12544 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0313.g12544 ⟨a12543, trivial⟩

theorem a12545 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0313.g12545 ⟨trivial, a12544, a12542, trivial⟩

theorem a12546 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0313.g12546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12547 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0313.g12547 ⟨trivial, a12546, trivial⟩

theorem a12548 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0313.g12548 ⟨trivial, a12547, trivial, trivial, trivial⟩

theorem a12549 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0313.g12549 ⟨trivial, a12548, trivial⟩

theorem a12550 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0313.g12550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12551 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0313.g12551 ⟨a12550, a12549, a12545, trivial, a12541, trivial⟩

theorem a12552 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0313.g12552 ⟨a12551, a12539, a12531, trivial⟩

theorem a12553 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0313.g12553 ⟨a12552, trivial⟩

theorem a12554 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0313.g12554 ⟨trivial, trivial, trivial, trivial⟩

theorem a12555 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0313.g12555 ⟨trivial, trivial, trivial, trivial⟩

theorem a12556 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0313.g12556 ⟨trivial, a12555, trivial⟩

theorem a12557 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0313.g12557 ⟨trivial, a12556, trivial, trivial, trivial, trivial, trivial⟩

theorem a12558 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0313.g12558 ⟨a12557, a12554, trivial⟩

theorem a12559 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0313.g12559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12560 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12560 ⟨trivial, a12559, trivial⟩

theorem a12561 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0314.g12561 ⟨trivial, a12560, trivial, trivial, trivial, trivial, trivial⟩

theorem a12562 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0314.g12562 ⟨a12561, trivial, trivial⟩

theorem a12563 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12563 ⟨trivial, a12562, trivial⟩

theorem a12564 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0314.g12564 ⟨trivial, trivial, trivial, trivial⟩

theorem a12565 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0314.g12565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12566 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12566 ⟨trivial, a12565, trivial⟩

theorem a12567 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0314.g12567 ⟨trivial, a12566, trivial, trivial⟩

theorem a12568 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0314.g12568 ⟨trivial, trivial, trivial, trivial⟩

theorem a12569 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12569 ⟨trivial, a12568, trivial⟩

theorem a12570 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block0314.g12570 ⟨trivial, a12569, a12567, trivial, trivial, a12564, trivial⟩

theorem a12571 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0314.g12571 ⟨a12570, a12563, trivial, a12558, trivial⟩

theorem a12572 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0314.g12572 ⟨a12571, a12553, trivial⟩

theorem a12573 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0314.g12573 ⟨trivial, trivial, trivial, trivial⟩

theorem a12574 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12574 ⟨trivial, a12573, trivial⟩

theorem a12575 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12575 ⟨trivial, a12574, trivial⟩

theorem a12576 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0314.g12576 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12577 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0314.g12577 ⟨a12576, a12575, trivial, trivial⟩

theorem a12578 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0314.g12578 ⟨a12577, trivial, trivial⟩

theorem a12579 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0314.g12579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12580 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0314.g12580 ⟨a12579, trivial, trivial, trivial⟩

theorem a12581 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0314.g12581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12582 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0314.g12582 ⟨a12581, trivial, trivial, trivial, trivial⟩

theorem a12583 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12583 ⟨trivial, a12582, trivial⟩

theorem a12584 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12584 ⟨trivial, a12583, trivial⟩

theorem a12585 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0314.g12585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12586 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0314.g12586 ⟨trivial, trivial, trivial⟩

theorem a12587 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 54 Block0314.g12587 ⟨trivial, trivial, a12586, trivial, trivial, a12585, trivial⟩

theorem a12588 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0314.g12588 ⟨a12587, a12584, trivial, trivial, a12580, trivial⟩

theorem a12589 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0314.g12589 ⟨a12588, a12578, trivial⟩

theorem a12590 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0314.g12590 ⟨trivial, trivial, trivial, trivial⟩

theorem a12591 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0314.g12591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12592 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0314.g12592 ⟨a12591, trivial, trivial, trivial, a12590, trivial⟩

theorem a12593 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0314.g12593 ⟨a12592, a12589, trivial⟩

theorem a12594 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0314.g12594 ⟨trivial, trivial, trivial⟩

theorem a12595 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0314.g12595 ⟨trivial, a12594, trivial⟩

theorem a12596 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0314.g12596 ⟨a12595, a12593, trivial⟩

theorem a12597 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0314.g12597 ⟨trivial, trivial, trivial⟩

theorem a12598 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0314.g12598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12599 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0314.g12599 ⟨trivial, trivial, trivial, trivial⟩

theorem a12600 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12600 ⟨trivial, a12599, trivial⟩

theorem a12601 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0315.g12601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12602 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block0315.g12602 ⟨a12601, a12600, a12598, trivial, trivial, trivial, trivial⟩

theorem a12603 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0315.g12603 ⟨a12602, a12597, trivial⟩

theorem a12604 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0315.g12604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12605 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0315.g12605 ⟨a12604, trivial, trivial⟩

theorem a12606 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12606 ⟨trivial, a12605, trivial⟩

theorem a12607 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0315.g12607 ⟨trivial, trivial, trivial, trivial⟩

theorem a12608 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0315.g12608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a12607, trivial⟩

theorem a12609 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0315.g12609 ⟨a12608, a12606, a12603, trivial⟩

theorem a12610 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0315.g12610 ⟨trivial, trivial, trivial⟩

theorem a12611 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0315.g12611 ⟨trivial, a12610, trivial, trivial⟩

theorem a12612 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12612 ⟨trivial, a12611, trivial⟩

theorem a12613 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0315.g12613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12614 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0315.g12614 ⟨a12613, trivial, trivial, trivial⟩

theorem a12615 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12615 ⟨trivial, a12614, trivial⟩

theorem a12616 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0315.g12616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12617 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0315.g12617 ⟨a12616, a12615, trivial, trivial⟩

theorem a12618 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0315.g12618 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12619 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0315.g12619 ⟨a12618, a12617, trivial⟩

theorem a12620 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12620 ⟨trivial, a12619, trivial⟩

theorem a12621 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0315.g12621 ⟨trivial, a12620, a12612, trivial⟩

theorem a12622 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0315.g12622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12623 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0315.g12623 ⟨a12622, trivial, trivial⟩

theorem a12624 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0315.g12624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12625 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12625 ⟨trivial, a12624, trivial⟩

theorem a12626 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0315.g12626 ⟨trivial, a12625, trivial, trivial, trivial, trivial, trivial⟩

theorem a12627 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0315.g12627 ⟨a12626, a12623, trivial⟩

theorem a12628 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0315.g12628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12629 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0315.g12629 ⟨a12628, trivial, trivial⟩

theorem a12630 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12630 ⟨trivial, a12629, trivial⟩

theorem a12631 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0315.g12631 ⟨trivial, trivial, trivial, trivial⟩

theorem a12632 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0315.g12632 ⟨trivial, trivial, trivial, trivial⟩

theorem a12633 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12633 ⟨trivial, a12632, trivial⟩

theorem a12634 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0315.g12634 ⟨trivial, a12633, trivial, trivial, trivial, a12631, trivial⟩

theorem a12635 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0315.g12635 ⟨a12634, a12630, a12627, trivial⟩

theorem a12636 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12636 ⟨trivial, a12635, trivial⟩

theorem a12637 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0315.g12637 ⟨trivial, trivial, trivial, trivial⟩

theorem a12638 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0315.g12638 ⟨trivial, a12637, trivial⟩

theorem a12639 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0315.g12639 ⟨trivial, a12638, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
