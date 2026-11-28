module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2112
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2113
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2114
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2115
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0525
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0526
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0527

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a84480 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84480 ⟨trivial, a84479, trivial⟩

theorem a84481 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84481 ⟨trivial, a84480, trivial⟩

theorem a84482 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2112.g84482 ⟨trivial, a84481, trivial, trivial, trivial⟩

theorem a84483 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2112.g84483 ⟨trivial, trivial, trivial⟩

theorem a84484 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2112.g84484 ⟨trivial, a84483, trivial, trivial, trivial⟩

theorem a84485 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84485 ⟨trivial, a84484, trivial⟩

theorem a84486 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2112.g84486 ⟨trivial, a84485, trivial, trivial, a84482, trivial⟩

theorem a84487 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2112.g84487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84488 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2112.g84488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84489 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84489 ⟨trivial, a84488, trivial⟩

theorem a84490 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2112.g84490 ⟨trivial, a84489, a84487, trivial⟩

theorem a84491 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2112.g84491 ⟨a84490, trivial⟩

theorem a84492 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2112.g84492 ⟨trivial, a84491, trivial, trivial, trivial⟩

theorem a84493 : GoodAt (mkPar 12 5) tab12 [5, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2112.g84493 ⟨trivial, trivial, trivial, a84492, trivial⟩

theorem a84494 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2112.g84494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84495 : GoodAt (mkPar 12 5) tab12 [2, 6, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84495 ⟨trivial, a84494, trivial⟩

theorem a84496 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2112.g84496 ⟨trivial, a84495, trivial, trivial, trivial⟩

theorem a84497 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2112.g84497 ⟨trivial, trivial, trivial, trivial⟩

theorem a84498 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84498 ⟨trivial, a84497, trivial⟩

theorem a84499 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84499 ⟨trivial, a84498, trivial⟩

theorem a84500 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84500 ⟨trivial, a84499, trivial⟩

theorem a84501 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2112.g84501 ⟨trivial, a84500, trivial, trivial, trivial⟩

theorem a84502 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2112.g84502 ⟨trivial, trivial, trivial⟩

theorem a84503 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84503 ⟨trivial, a84502, trivial⟩

theorem a84504 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2112.g84504 ⟨trivial, a84503, trivial, trivial, trivial⟩

theorem a84505 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84505 ⟨trivial, a84504, trivial⟩

theorem a84506 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2112.g84506 ⟨trivial, a84505, trivial, trivial, a84501, trivial⟩

theorem a84507 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84507 ⟨trivial, a84506, trivial⟩

theorem a84508 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2112.g84508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84509 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2112.g84509 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84510 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2112.g84510 ⟨a84509, trivial⟩

theorem a84511 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2112.g84511 ⟨a84510, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a84508, trivial⟩

theorem a84512 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block2112.g84512 ⟨a84511, a84507, trivial, a84496, a84493, trivial, trivial, trivial, trivial, a84486, trivial⟩

theorem a84513 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2112.g84513 ⟨a84512, a84476, trivial, a84449, a84435, trivial, trivial, trivial, a84425, trivial⟩

theorem a84514 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2112.g84514 ⟨a84513, a84396, trivial, a84337, trivial, trivial, a84327, trivial⟩

theorem a84515 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2112.g84515 ⟨a84514, a84275, a84154, trivial⟩

theorem a84516 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2112.g84516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84517 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2112.g84517 ⟨a84516, trivial, trivial⟩

theorem a84518 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2112.g84518 ⟨trivial, a84517, trivial⟩

theorem a84519 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2112.g84519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84520 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2113.g84520 ⟨a84519, trivial, trivial, trivial, trivial, trivial⟩

theorem a84521 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2113.g84521 ⟨a84520, a84518, trivial⟩

theorem a84522 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2113.g84522 ⟨trivial, a84521, trivial⟩

theorem a84523 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2113.g84523 ⟨trivial, trivial, trivial, trivial⟩

theorem a84524 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2113.g84524 ⟨trivial, a84523, trivial⟩

theorem a84525 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2113.g84525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84526 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2113.g84526 ⟨a84525, trivial⟩

theorem a84527 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2113.g84527 ⟨trivial, a84526, trivial, trivial, trivial, trivial⟩

theorem a84528 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2113.g84528 ⟨a84527, a84524, trivial, trivial, trivial, trivial⟩

theorem a84529 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2113.g84529 ⟨a84528, a84522, trivial, trivial⟩

theorem a84530 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2113.g84530 ⟨a84529, trivial, trivial⟩

theorem a84531 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2113.g84531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84532 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2113.g84532 ⟨a84531, trivial, trivial⟩

theorem a84533 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2113.g84533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84534 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2113.g84534 ⟨trivial, a84533, trivial⟩

theorem a84535 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2113.g84535 ⟨trivial, a84534, trivial, trivial, trivial, trivial⟩

theorem a84536 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2113.g84536 ⟨a84535, trivial, trivial, a84532, trivial⟩

theorem a84537 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2113.g84537 ⟨a84536, a84530, trivial⟩

theorem a84538 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2113.g84538 ⟨trivial, trivial, trivial⟩

theorem a84539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2113.g84539 ⟨trivial, a84538, trivial⟩

theorem a84540 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2113.g84540 ⟨trivial, trivial, trivial⟩

theorem a84541 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2113.g84541 ⟨trivial, a84540, trivial⟩

theorem a84542 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2113.g84542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84543 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2113.g84543 ⟨a84542, a84541, trivial, trivial, trivial, a84539, trivial⟩

theorem a84544 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2113.g84544 ⟨a84543, trivial, trivial⟩

theorem a84545 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2113.g84545 ⟨trivial, trivial, trivial, trivial⟩

theorem a84546 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2113.g84546 ⟨trivial, trivial, trivial, trivial, trivial, a84545, trivial⟩

theorem a84547 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2113.g84547 ⟨a84546, trivial, a84544, trivial⟩

theorem a84548 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2113.g84548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84549 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2113.g84549 ⟨a84548, trivial, trivial⟩

theorem a84550 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2113.g84550 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84551 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2113.g84551 ⟨a84550, a84549, trivial⟩

theorem a84552 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2113.g84552 ⟨trivial, a84551, trivial⟩

theorem a84553 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2113.g84553 ⟨trivial, trivial, trivial⟩

theorem a84554 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2113.g84554 ⟨trivial, trivial, trivial, trivial⟩

theorem a84555 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2113.g84555 ⟨trivial, a84554, trivial⟩

theorem a84556 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2113.g84556 ⟨trivial, a84555, trivial, trivial, trivial, a84553, trivial⟩

theorem a84557 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2113.g84557 ⟨a84556, a84552, trivial, trivial⟩

theorem a84558 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2113.g84558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84559 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2113.g84559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84560 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84560 ⟨trivial, a84559, trivial⟩

theorem a84561 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2114.g84561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84562 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2114.g84562 ⟨a84561, a84560, trivial, trivial, a84558, trivial⟩

theorem a84563 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2114.g84563 ⟨a84562, a84557, trivial⟩

theorem a84564 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84564 ⟨trivial, a84563, trivial⟩

theorem a84565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2114.g84565 ⟨trivial, trivial, trivial⟩

theorem a84566 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84566 ⟨trivial, a84565, trivial⟩

theorem a84567 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2114.g84567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84568 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2114.g84568 ⟨a84567, a84566, trivial, trivial⟩

theorem a84569 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2114.g84569 ⟨trivial, trivial, trivial⟩

theorem a84570 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2114.g84570 ⟨trivial, a84569, trivial, a84568, trivial⟩

theorem a84571 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2114.g84571 ⟨trivial, trivial, trivial⟩

theorem a84572 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84572 ⟨trivial, a84571, trivial⟩

theorem a84573 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2114.g84573 ⟨trivial, a84572, trivial, trivial, trivial⟩

theorem a84574 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2114.g84574 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84575 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84575 ⟨trivial, a84574, trivial⟩

theorem a84576 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2114.g84576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84577 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2114.g84577 ⟨a84576, a84575, a84573, trivial⟩

theorem a84578 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84578 ⟨trivial, a84577, trivial⟩

theorem a84579 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2114.g84579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84580 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2114.g84580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84581 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84581 ⟨trivial, a84580, trivial⟩

theorem a84582 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2114.g84582 ⟨trivial, a84581, trivial, trivial, trivial, trivial, trivial, a84579, trivial⟩

theorem a84583 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2114.g84583 ⟨a84582, a84578, trivial, trivial, trivial, trivial, a84570, trivial⟩

theorem a84584 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2114.g84584 ⟨a84583, a84564, trivial, trivial, a84547, trivial⟩

theorem a84585 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2114.g84585 ⟨a84584, a84537, trivial⟩

theorem a84586 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2114.g84586 ⟨trivial, trivial, trivial⟩

theorem a84587 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84587 ⟨trivial, a84586, trivial⟩

theorem a84588 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2114.g84588 ⟨trivial, a84587, trivial, trivial, trivial, trivial⟩

theorem a84589 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2114.g84589 ⟨a84588, trivial, trivial⟩

theorem a84590 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84590 ⟨trivial, a84589, trivial⟩

theorem a84591 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2114.g84591 ⟨a84590, trivial⟩

theorem a84592 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2114.g84592 ⟨trivial, trivial, trivial⟩

theorem a84593 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84593 ⟨trivial, a84592, trivial⟩

theorem a84594 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2114.g84594 ⟨trivial, a84593, trivial, trivial, trivial, trivial⟩

theorem a84595 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2114.g84595 ⟨a84594, trivial, trivial⟩

theorem a84596 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2114.g84596 ⟨trivial, trivial, trivial⟩

theorem a84597 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2114.g84597 ⟨trivial, a84596, trivial⟩

theorem a84598 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2114.g84598 ⟨trivial, a84597, trivial, trivial, trivial, trivial⟩

theorem a84599 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2114.g84599 ⟨a84598, trivial, trivial⟩

theorem a84600 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2115.g84600 ⟨trivial, a84599, trivial⟩

theorem a84601 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2115.g84601 ⟨trivial, a84600, a84595, trivial⟩

theorem a84602 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2115.g84602 ⟨a84601, a84591, a84585, trivial⟩

theorem a84603 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2115.g84603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2115.g84604 ⟨a84603, trivial, trivial⟩

theorem a84605 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2115.g84605 ⟨trivial, trivial, trivial, trivial⟩

theorem a84606 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2115.g84606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84607 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2115.g84607 ⟨a84606, trivial, trivial, trivial, a84605, trivial⟩

theorem a84608 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2115.g84608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84609 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2115.g84609 ⟨a84608, trivial, a84607, trivial⟩

theorem a84610 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2115.g84610 ⟨trivial, a84609, trivial⟩

theorem a84611 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2115.g84611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84612 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2115.g84612 ⟨trivial, trivial, a84611, trivial⟩

theorem a84613 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2115.g84613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84614 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2115.g84614 ⟨trivial, trivial, trivial, a84613, trivial⟩

theorem a84615 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2115.g84615 ⟨trivial, a84614, trivial⟩

theorem a84616 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2115.g84616 ⟨trivial, a84615, trivial, trivial, trivial, trivial, a84612, trivial⟩

theorem a84617 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2115.g84617 ⟨a84616, a84610, trivial, trivial, trivial, trivial⟩

theorem a84618 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2115.g84618 ⟨a84617, a84604, trivial, trivial⟩

theorem a84619 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2115.g84619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84620 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2115.g84620 ⟨a84619, trivial, trivial, trivial⟩

theorem a84621 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2115.g84621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84622 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2115.g84622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84623 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2115.g84623 ⟨trivial, a84622, trivial⟩

theorem a84624 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2115.g84624 ⟨trivial, a84623, trivial, trivial, trivial, trivial, a84621, trivial⟩

theorem a84625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2115.g84625 ⟨a84624, trivial, trivial, trivial, a84620, trivial⟩

theorem a84626 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2115.g84626 ⟨a84625, a84618, trivial⟩

theorem a84627 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2115.g84627 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84628 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2115.g84628 ⟨trivial, trivial, a84627, trivial⟩

theorem a84629 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2115.g84629 ⟨trivial, a84628, trivial⟩

theorem a84630 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2115.g84630 ⟨trivial, a84629, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84631 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2115.g84631 ⟨a84630, trivial, trivial, trivial⟩

theorem a84632 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2115.g84632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2115.g84633 ⟨a84632, trivial, trivial, trivial⟩

theorem a84634 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2115.g84634 ⟨trivial, a84633, trivial⟩

theorem a84635 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2115.g84635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84636 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2115.g84636 ⟨trivial, a84635, trivial⟩

theorem a84637 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2115.g84637 ⟨trivial, a84636, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2115.g84638 ⟨a84637, a84634, a84631, trivial⟩

theorem a84639 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2115.g84639 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
