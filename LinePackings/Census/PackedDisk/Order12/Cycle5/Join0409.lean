module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1636
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1637
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1638
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1639
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0408

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a65440 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65440 ⟨trivial, a65439, trivial⟩

theorem a65441 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1636.g65441 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65442 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1636.g65442 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65443 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65443 ⟨trivial, a65442, trivial⟩

theorem a65444 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1636.g65444 ⟨trivial, a65443, trivial, trivial, trivial, trivial, trivial, a65441, trivial⟩

theorem a65445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1636.g65445 ⟨a65444, a65440, a65434, trivial, trivial⟩

theorem a65446 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1636.g65446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1636.g65447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65448 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65448 ⟨trivial, a65447, trivial⟩

theorem a65449 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1636.g65449 ⟨trivial, a65448, a65446, trivial⟩

theorem a65450 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65450 ⟨trivial, a65449, trivial⟩

theorem a65451 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1636.g65451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65452 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block1636.g65452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a65451, trivial⟩

theorem a65453 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 11 Block1636.g65453 ⟨a65452, trivial, a65450, trivial, trivial, trivial⟩

theorem a65454 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65454 ⟨trivial, a65453, trivial⟩

theorem a65455 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1636.g65455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65456 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1636.g65456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65457 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65457 ⟨trivial, a65456, trivial⟩

theorem a65458 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1636.g65458 ⟨trivial, a65457, trivial, trivial, trivial, trivial, trivial, a65455, trivial⟩

theorem a65459 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1636.g65459 ⟨a65458, a65454, trivial, trivial, trivial⟩

theorem a65460 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65460 ⟨trivial, a65459, trivial⟩

theorem a65461 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1636.g65461 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65462 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65462 ⟨trivial, a65461, trivial⟩

theorem a65463 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1636.g65463 ⟨trivial, a65462, trivial, trivial, trivial, trivial⟩

theorem a65464 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1636.g65464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65465 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65465 ⟨trivial, a65464, trivial⟩

theorem a65466 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1636.g65466 ⟨trivial, a65465, trivial, trivial, trivial, trivial⟩

theorem a65467 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65467 ⟨trivial, a65466, trivial⟩

theorem a65468 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1636.g65468 ⟨trivial, a65467, trivial, trivial, trivial, trivial, trivial, a65463, trivial⟩

theorem a65469 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1636.g65469 ⟨a65468, a65460, trivial, trivial, a65445, trivial⟩

theorem a65470 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1636.g65470 ⟨a65469, a65430, trivial⟩

theorem a65471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1636.g65471 ⟨a65470, trivial⟩

theorem a65472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1636.g65472 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65473 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1636.g65473 ⟨trivial, trivial, trivial⟩

theorem a65474 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65474 ⟨trivial, a65473, trivial⟩

theorem a65475 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1636.g65475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65476 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1636.g65476 ⟨trivial, trivial, trivial, a65475, trivial⟩

theorem a65477 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1636.g65477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a65476, trivial⟩

theorem a65478 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block1636.g65478 ⟨a65477, a65474, trivial, a65472, trivial, trivial⟩

theorem a65479 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1636.g65479 ⟨trivial, a65478, trivial⟩

theorem a65480 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1637.g65480 ⟨trivial, trivial, trivial, trivial⟩

theorem a65481 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1637.g65481 ⟨a65480, a65479, trivial⟩

theorem a65482 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1637.g65482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65483 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1637.g65483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65484 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65484 ⟨trivial, a65483, trivial⟩

theorem a65485 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65485 ⟨trivial, a65484, trivial⟩

theorem a65486 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1637.g65486 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65487 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65487 ⟨trivial, a65486, trivial⟩

theorem a65488 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1637.g65488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65489 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 62 Block1637.g65489 ⟨a65488, a65487, a65485, trivial, trivial, trivial, trivial, trivial, a65482, trivial⟩

theorem a65490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1637.g65490 ⟨a65489, a65481, trivial, trivial, trivial⟩

theorem a65491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65491 ⟨trivial, a65490, trivial⟩

theorem a65492 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1637.g65492 ⟨trivial, trivial, trivial, trivial⟩

theorem a65493 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1637.g65493 ⟨trivial, a65492, trivial, trivial, trivial⟩

theorem a65494 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1637.g65494 ⟨trivial, trivial, trivial, trivial⟩

theorem a65495 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1637.g65495 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65496 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65496 ⟨trivial, a65495, trivial⟩

theorem a65497 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block1637.g65497 ⟨trivial, a65496, a65494, trivial, trivial, trivial⟩

theorem a65498 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65498 ⟨trivial, a65497, trivial⟩

theorem a65499 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1637.g65499 ⟨trivial, a65498, trivial, trivial, trivial, trivial, a65493, trivial⟩

theorem a65500 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1637.g65500 ⟨a65499, a65491, trivial, trivial⟩

theorem a65501 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1637.g65501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65502 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65502 ⟨trivial, a65501, trivial⟩

theorem a65503 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1637.g65503 ⟨trivial, a65502, trivial, trivial, trivial⟩

theorem a65504 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1637.g65504 ⟨trivial, trivial, trivial⟩

theorem a65505 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 27 Block1637.g65505 ⟨trivial, trivial, a65504, trivial, trivial, trivial⟩

theorem a65506 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65506 ⟨trivial, a65505, trivial⟩

theorem a65507 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1637.g65507 ⟨trivial, a65506, trivial, trivial, trivial⟩

theorem a65508 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1637.g65508 ⟨trivial, a65507, trivial⟩

theorem a65509 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1637.g65509 ⟨trivial, a65508, trivial, trivial, a65503, trivial⟩

theorem a65510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1637.g65510 ⟨a65509, a65500, trivial⟩

theorem a65511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1637.g65511 ⟨a65510, trivial⟩

theorem a65512 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1637.g65512 ⟨a65511, a65471, trivial⟩

theorem a65513 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1637.g65513 ⟨a65512, trivial⟩

theorem a65514 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1637.g65514 ⟨a65513, trivial⟩

theorem a65515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1637.g65515 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65516 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1637.g65516 ⟨a65515, trivial⟩

theorem a65517 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1637.g65517 ⟨a65516, trivial, trivial⟩

theorem a65518 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1637.g65518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65519 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1637.g65519 ⟨a65518, trivial⟩

theorem a65520 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1638.g65520 ⟨trivial, a65519, trivial, trivial⟩

theorem a65521 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1638.g65521 ⟨a65520, a65517, trivial⟩

theorem a65522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1638.g65522 ⟨trivial, trivial, trivial⟩

theorem a65523 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1638.g65523 ⟨trivial, trivial, trivial⟩

theorem a65524 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1638.g65524 ⟨trivial, a65523, trivial⟩

theorem a65525 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1638.g65525 ⟨trivial, trivial, trivial⟩

theorem a65526 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1638.g65526 ⟨trivial, a65525, trivial⟩

theorem a65527 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1638.g65527 ⟨trivial, a65526, trivial⟩

theorem a65528 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1638.g65528 ⟨trivial, a65527, trivial⟩

theorem a65529 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1638.g65529 ⟨trivial, trivial, trivial, trivial, a65528, trivial⟩

theorem a65530 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1638.g65530 ⟨a65529, a65524, a65522, trivial⟩

theorem a65531 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1638.g65531 ⟨trivial, trivial, trivial⟩

theorem a65532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1638.g65532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1638.g65533 ⟨a65532, a65531, trivial⟩

theorem a65534 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1638.g65534 ⟨trivial, trivial, trivial⟩

theorem a65535 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1638.g65535 ⟨trivial, a65534, trivial⟩

theorem a65536 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1638.g65536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1638.g65537 ⟨a65536, a65535, trivial, trivial, a65533, trivial⟩

theorem a65538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1638.g65538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65539 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1638.g65539 ⟨trivial, trivial, trivial, trivial, trivial, a65538, trivial⟩

theorem a65540 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1638.g65540 ⟨a65539, a65537, trivial⟩

theorem a65541 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1638.g65541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65542 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1638.g65542 ⟨trivial, trivial, a65541, trivial⟩

theorem a65543 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1638.g65543 ⟨trivial, trivial, trivial, trivial⟩

theorem a65544 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1638.g65544 ⟨trivial, a65543, trivial⟩

theorem a65545 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1638.g65545 ⟨trivial, a65544, trivial, trivial, trivial, a65542, trivial⟩

theorem a65546 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1638.g65546 ⟨a65545, trivial, a65540, trivial⟩

theorem a65547 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1638.g65547 ⟨trivial, trivial, trivial⟩

theorem a65548 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1638.g65548 ⟨trivial, a65547, trivial, trivial⟩

theorem a65549 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1638.g65549 ⟨trivial, trivial, trivial, trivial⟩

theorem a65550 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1638.g65550 ⟨trivial, trivial, trivial, trivial, a65549, trivial⟩

theorem a65551 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1638.g65551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65552 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1638.g65552 ⟨trivial, a65551, trivial⟩

theorem a65553 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1638.g65553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65554 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1638.g65554 ⟨a65553, a65552, a65550, trivial⟩

theorem a65555 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1638.g65555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65556 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1638.g65556 ⟨trivial, trivial, trivial, trivial, a65555, trivial⟩

theorem a65557 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1638.g65557 ⟨a65556, a65554, trivial⟩

theorem a65558 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1638.g65558 ⟨trivial, a65557, trivial⟩

theorem a65559 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1638.g65559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65560 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1639.g65560 ⟨trivial, trivial, a65559, trivial⟩

theorem a65561 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1639.g65561 ⟨trivial, trivial, trivial, trivial⟩

theorem a65562 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65562 ⟨trivial, a65561, trivial⟩

theorem a65563 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1639.g65563 ⟨trivial, a65562, trivial, a65560, trivial⟩

theorem a65564 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1639.g65564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65565 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1639.g65565 ⟨trivial, trivial, trivial, a65564, trivial⟩

theorem a65566 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1639.g65566 ⟨trivial, trivial, a65565, trivial⟩

theorem a65567 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65567 ⟨trivial, a65566, trivial⟩

theorem a65568 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1639.g65568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65569 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1639.g65569 ⟨a65568, a65567, trivial, trivial, trivial, trivial, trivial, a65563, trivial⟩

theorem a65570 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1639.g65570 ⟨a65569, a65558, trivial, a65548, trivial, trivial, a65546, trivial⟩

theorem a65571 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1639.g65571 ⟨a65570, a65530, trivial, trivial⟩

theorem a65572 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1639.g65572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65573 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1639.g65573 ⟨a65572, trivial, trivial, trivial⟩

theorem a65574 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65574 ⟨trivial, a65573, trivial⟩

theorem a65575 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1639.g65575 ⟨a65574, a65571, trivial⟩

theorem a65576 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1639.g65576 ⟨trivial, trivial, trivial, trivial⟩

theorem a65577 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65577 ⟨trivial, a65576, trivial⟩

theorem a65578 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65578 ⟨trivial, a65577, trivial⟩

theorem a65579 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65579 ⟨trivial, a65578, trivial⟩

theorem a65580 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65580 ⟨trivial, a65579, trivial⟩

theorem a65581 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1639.g65581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65582 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1639.g65582 ⟨a65581, a65580, trivial, trivial⟩

theorem a65583 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1639.g65583 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65584 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65584 ⟨trivial, a65583, trivial⟩

theorem a65585 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1639.g65585 ⟨trivial, trivial, a65584, trivial⟩

theorem a65586 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1639.g65586 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65587 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1639.g65587 ⟨trivial, trivial, a65586, trivial⟩

theorem a65588 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65588 ⟨trivial, a65587, trivial⟩

theorem a65589 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1639.g65589 ⟨trivial, a65588, trivial⟩

theorem a65590 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1639.g65590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65591 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1639.g65591 ⟨a65590, a65589, trivial, trivial, trivial, trivial, a65585, trivial⟩

theorem a65592 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1639.g65592 ⟨a65591, a65582, trivial, trivial⟩

theorem a65593 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1639.g65593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65594 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1639.g65594 ⟨a65593, trivial, trivial, trivial, trivial⟩

theorem a65595 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1639.g65595 ⟨trivial, trivial, trivial, trivial⟩

theorem a65596 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1639.g65596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1639.g65597 ⟨a65596, trivial, trivial, trivial, a65595, trivial⟩

theorem a65598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1639.g65598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65599 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1639.g65599 ⟨trivial, trivial, trivial, trivial, trivial, a65598, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
