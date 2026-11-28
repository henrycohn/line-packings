module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2512
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2513
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2514
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2515
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0627

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a100480 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2512.g100480 ⟨trivial, trivial, trivial, trivial, trivial, a100479, trivial⟩

theorem a100481 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2512.g100481 ⟨a100480, a100478, a100476, trivial, trivial, a100475, trivial⟩

theorem a100482 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2512.g100482 ⟨a100481, a100471, a100469, trivial⟩

theorem a100483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2512.g100483 ⟨trivial, trivial, trivial, trivial⟩

theorem a100484 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2512.g100484 ⟨trivial, a100483, trivial⟩

theorem a100485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2512.g100485 ⟨a100484, a100482, trivial⟩

theorem a100486 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2512.g100486 ⟨trivial, trivial, trivial, trivial⟩

theorem a100487 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2512.g100487 ⟨trivial, trivial, trivial, trivial⟩

theorem a100488 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2512.g100488 ⟨trivial, a100487, trivial⟩

theorem a100489 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2512.g100489 ⟨trivial, a100488, a100486, trivial⟩

theorem a100490 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2512.g100490 ⟨a100489, a100485, trivial⟩

theorem a100491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2512.g100491 ⟨trivial, trivial, trivial⟩

theorem a100492 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2512.g100492 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100493 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2512.g100493 ⟨trivial, a100492, trivial⟩

theorem a100494 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2512.g100494 ⟨trivial, trivial, trivial, trivial, trivial, a100493, trivial⟩

theorem a100495 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2512.g100495 ⟨a100494, a100491, trivial, trivial⟩

theorem a100496 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2512.g100496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100497 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2512.g100497 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100498 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2512.g100498 ⟨a100497, a100496, trivial⟩

theorem a100499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2512.g100499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100500 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2512.g100500 ⟨trivial, a100499, trivial⟩

theorem a100501 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2512.g100501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100502 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2512.g100502 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100503 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2512.g100503 ⟨trivial, a100502, trivial⟩

theorem a100504 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2512.g100504 ⟨trivial, a100503, trivial⟩

theorem a100505 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2512.g100505 ⟨trivial, a100504, a100501, a100500, trivial⟩

theorem a100506 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2512.g100506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100507 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2512.g100507 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100508 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2512.g100508 ⟨trivial, a100507, trivial⟩

theorem a100509 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2512.g100509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100510 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2512.g100510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a100509, trivial⟩

theorem a100511 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2512.g100511 ⟨a100510, a100508, trivial, a100506, trivial, trivial, trivial, a100505, trivial⟩

theorem a100512 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2512.g100512 ⟨a100511, trivial, a100498, a100495, trivial⟩

theorem a100513 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2512.g100513 ⟨trivial, trivial, trivial⟩

theorem a100514 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2512.g100514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100515 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2512.g100515 ⟨a100514, trivial, trivial, trivial, trivial⟩

theorem a100516 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2512.g100516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100517 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2512.g100517 ⟨a100516, trivial, trivial, trivial, trivial⟩

theorem a100518 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2512.g100518 ⟨trivial, a100517, trivial⟩

theorem a100519 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2512.g100519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100520 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2513.g100520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100519, trivial⟩

theorem a100521 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2513.g100521 ⟨a100520, a100518, trivial, a100515, trivial⟩

theorem a100522 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100522 ⟨trivial, a100521, trivial⟩

theorem a100523 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2513.g100523 ⟨trivial, trivial, trivial, trivial⟩

theorem a100524 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2513.g100524 ⟨a100523, a100522, trivial⟩

theorem a100525 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2513.g100525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100526 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2513.g100526 ⟨a100525, trivial, trivial, trivial⟩

theorem a100527 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2513.g100527 ⟨trivial, trivial, trivial, trivial⟩

theorem a100528 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2513.g100528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100529 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2513.g100529 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100530 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100530 ⟨trivial, a100529, trivial⟩

theorem a100531 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2513.g100531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100532 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2513.g100532 ⟨a100531, a100530, trivial, trivial, trivial, trivial, a100528, trivial⟩

theorem a100533 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2513.g100533 ⟨a100532, a100527, a100526, trivial⟩

theorem a100534 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100534 ⟨trivial, a100533, trivial⟩

theorem a100535 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2513.g100535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100536 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2513.g100536 ⟨trivial, trivial, trivial, trivial⟩

theorem a100537 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2513.g100537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100538 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100538 ⟨trivial, a100537, trivial⟩

theorem a100539 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2513.g100539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100540 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 4 Block2513.g100540 ⟨a100539, a100538, trivial, a100536, a100535, trivial⟩

theorem a100541 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2513.g100541 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100542 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100542 ⟨trivial, a100541, trivial⟩

theorem a100543 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100543 ⟨trivial, a100542, trivial⟩

theorem a100544 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2513.g100544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100545 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2513.g100545 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100546 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100546 ⟨trivial, a100545, trivial⟩

theorem a100547 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2513.g100547 ⟨trivial, a100546, trivial, a100544, trivial⟩

theorem a100548 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100548 ⟨trivial, a100547, trivial⟩

theorem a100549 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2513.g100549 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100550 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2513.g100550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100549, trivial⟩

theorem a100551 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2513.g100551 ⟨a100550, a100548, a100543, trivial, trivial, trivial, trivial, a100540, trivial⟩

theorem a100552 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2513.g100552 ⟨a100551, a100534, a100524, a100513, trivial, trivial, a100512, trivial⟩

theorem a100553 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2513.g100553 ⟨a100552, a100490, trivial, trivial⟩

theorem a100554 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2513.g100554 ⟨trivial, trivial, trivial, trivial⟩

theorem a100555 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100555 ⟨trivial, a100554, trivial⟩

theorem a100556 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100556 ⟨trivial, a100555, trivial⟩

theorem a100557 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2513.g100557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100558 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2513.g100558 ⟨a100557, a100556, trivial, trivial⟩

theorem a100559 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2513.g100559 ⟨trivial, a100558, trivial⟩

theorem a100560 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2514.g100560 ⟨a100559, a100553, trivial⟩

theorem a100561 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2514.g100561 ⟨trivial, trivial, trivial, trivial⟩

theorem a100562 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100562 ⟨trivial, a100561, trivial⟩

theorem a100563 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100563 ⟨trivial, a100562, trivial⟩

theorem a100564 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2514.g100564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100565 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2514.g100565 ⟨a100564, a100563, trivial, trivial⟩

theorem a100566 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2514.g100566 ⟨trivial, trivial, trivial, trivial⟩

theorem a100567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100567 ⟨trivial, a100566, trivial⟩

theorem a100568 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100568 ⟨trivial, a100567, trivial⟩

theorem a100569 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2514.g100569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100570 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2514.g100570 ⟨a100569, a100568, trivial, trivial⟩

theorem a100571 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100571 ⟨trivial, a100570, trivial⟩

theorem a100572 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2514.g100572 ⟨trivial, a100571, a100565, trivial⟩

theorem a100573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2514.g100573 ⟨a100572, a100560, a100465, trivial⟩

theorem a100574 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2514.g100574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100575 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2514.g100575 ⟨a100574, trivial, trivial, trivial⟩

theorem a100576 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2514.g100576 ⟨trivial, trivial, trivial, trivial⟩

theorem a100577 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100577 ⟨trivial, a100576, trivial⟩

theorem a100578 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2514.g100578 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100579 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2514.g100579 ⟨a100578, a100577, trivial, trivial, a100575, trivial⟩

theorem a100580 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2514.g100580 ⟨trivial, trivial, trivial, trivial⟩

theorem a100581 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100581 ⟨trivial, a100580, trivial⟩

theorem a100582 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2514.g100582 ⟨trivial, trivial, trivial, trivial⟩

theorem a100583 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2514.g100583 ⟨trivial, trivial, trivial, trivial, trivial, a100582, trivial⟩

theorem a100584 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2514.g100584 ⟨a100583, a100581, a100579, trivial⟩

theorem a100585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2514.g100585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100586 ⟨trivial, a100585, trivial⟩

theorem a100587 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2514.g100587 ⟨trivial, a100586, trivial, trivial⟩

theorem a100588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2514.g100588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100589 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100589 ⟨trivial, a100588, trivial⟩

theorem a100590 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100590 ⟨trivial, a100589, trivial⟩

theorem a100591 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2514.g100591 ⟨trivial, trivial, a100590, trivial⟩

theorem a100592 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2514.g100592 ⟨trivial, trivial, trivial, trivial, a100591, trivial⟩

theorem a100593 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2514.g100593 ⟨trivial, a100592, trivial⟩

theorem a100594 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2514.g100594 ⟨trivial, trivial, trivial, trivial⟩

theorem a100595 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2514.g100595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100594, trivial⟩

theorem a100596 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2514.g100596 ⟨a100595, trivial, a100593, a100587, trivial⟩

theorem a100597 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2514.g100597 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100598 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2514.g100598 ⟨trivial, trivial, trivial, trivial, a100597, trivial⟩

theorem a100599 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2514.g100599 ⟨trivial, trivial, trivial, a100598, trivial⟩

theorem a100600 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2515.g100600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100601 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2515.g100601 ⟨trivial, trivial, trivial, trivial⟩

theorem a100602 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2515.g100602 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100603 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2515.g100603 ⟨trivial, trivial, a100602, trivial⟩

theorem a100604 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2515.g100604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100605 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2515.g100605 ⟨a100604, a100603, a100601, trivial⟩

theorem a100606 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2515.g100606 ⟨trivial, a100605, trivial⟩

theorem a100607 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2515.g100607 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100608 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2515.g100608 ⟨trivial, trivial, trivial, trivial⟩

theorem a100609 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2515.g100609 ⟨a100608, trivial⟩

theorem a100610 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 510 Block2515.g100610 ⟨a100609, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a100607, trivial⟩

theorem a100611 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2515.g100611 ⟨a100610, a100606, a100600, a100599, trivial, trivial, trivial, a100596, trivial⟩

theorem a100612 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2515.g100612 ⟨a100611, a100584, trivial, trivial⟩

theorem a100613 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2515.g100613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100614 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2515.g100614 ⟨a100613, trivial, trivial, trivial, trivial⟩

theorem a100615 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2515.g100615 ⟨trivial, a100614, trivial⟩

theorem a100616 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2515.g100616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100617 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2515.g100617 ⟨a100616, a100615, trivial, trivial, trivial⟩

theorem a100618 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2515.g100618 ⟨trivial, trivial, trivial, trivial⟩

theorem a100619 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2515.g100619 ⟨a100618, trivial, a100617, trivial⟩

theorem a100620 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2515.g100620 ⟨trivial, trivial, trivial⟩

theorem a100621 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2515.g100621 ⟨trivial, a100620, trivial⟩

theorem a100622 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2515.g100622 ⟨trivial, a100621, trivial, trivial⟩

theorem a100623 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2515.g100623 ⟨trivial, a100622, trivial⟩

theorem a100624 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2515.g100624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100625 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2515.g100625 ⟨a100624, a100623, a100619, trivial⟩

theorem a100626 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2515.g100626 ⟨trivial, trivial, trivial, trivial⟩

theorem a100627 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2515.g100627 ⟨trivial, trivial, trivial, trivial⟩

theorem a100628 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2515.g100628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100627, trivial⟩

theorem a100629 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2515.g100629 ⟨a100628, trivial, trivial, trivial⟩

theorem a100630 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2515.g100630 ⟨trivial, a100629, trivial⟩

theorem a100631 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2515.g100631 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100632 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2515.g100632 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100633 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2515.g100633 ⟨trivial, a100632, trivial⟩

theorem a100634 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2515.g100634 ⟨trivial, a100633, trivial, trivial, trivial, trivial, trivial, a100631, trivial⟩

theorem a100635 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2515.g100635 ⟨a100634, a100630, a100626, trivial, trivial⟩

theorem a100636 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2515.g100636 ⟨trivial, trivial, trivial, trivial⟩

theorem a100637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2515.g100637 ⟨trivial, trivial, a100636, trivial⟩

theorem a100638 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2515.g100638 ⟨trivial, trivial, trivial, trivial⟩

theorem a100639 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2515.g100639 ⟨trivial, a100638, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
