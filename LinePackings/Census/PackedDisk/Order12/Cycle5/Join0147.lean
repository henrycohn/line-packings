module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0588
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0589
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0590
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0591
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0146

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a23520 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0588.g23520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23521 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23521 ⟨trivial, a23520, trivial⟩

theorem a23522 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0588.g23522 ⟨trivial, a23521, trivial, trivial, a23519, trivial⟩

theorem a23523 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0588.g23523 ⟨a23522, a23518, trivial⟩

theorem a23524 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23524 ⟨trivial, a23523, trivial⟩

theorem a23525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0588.g23525 ⟨trivial, trivial, trivial⟩

theorem a23526 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23526 ⟨trivial, a23525, trivial⟩

theorem a23527 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0588.g23527 ⟨trivial, a23526, trivial, trivial⟩

theorem a23528 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0588.g23528 ⟨trivial, trivial, trivial, a23527, trivial⟩

theorem a23529 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0588.g23529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23530 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0588.g23530 ⟨a23529, trivial, trivial⟩

theorem a23531 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23531 ⟨trivial, a23530, trivial⟩

theorem a23532 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0588.g23532 ⟨trivial, a23531, trivial, trivial, trivial⟩

theorem a23533 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0588.g23533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23534 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23534 ⟨trivial, a23533, trivial⟩

theorem a23535 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0588.g23535 ⟨trivial, a23534, a23532, trivial⟩

theorem a23536 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23536 ⟨trivial, a23535, trivial⟩

theorem a23537 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0588.g23537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23538 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23538 ⟨trivial, a23537, trivial⟩

theorem a23539 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0588.g23539 ⟨trivial, a23538, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23540 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0588.g23540 ⟨a23539, a23536, trivial, trivial, trivial, trivial, a23528, trivial⟩

theorem a23541 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0588.g23541 ⟨a23540, a23524, trivial, trivial, a23499, trivial⟩

theorem a23542 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0588.g23542 ⟨a23541, a23489, trivial⟩

theorem a23543 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0588.g23543 ⟨trivial, trivial, trivial⟩

theorem a23544 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0588.g23544 ⟨trivial, trivial, trivial⟩

theorem a23545 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0588.g23545 ⟨trivial, a23544, trivial, trivial, trivial, trivial⟩

theorem a23546 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0588.g23546 ⟨a23545, a23543, trivial⟩

theorem a23547 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0588.g23547 ⟨a23546, trivial⟩

theorem a23548 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0588.g23548 ⟨a23547, a23542, trivial⟩

theorem a23549 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0588.g23549 ⟨a23548, a23452, trivial⟩

theorem a23550 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0588.g23550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23551 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23551 ⟨trivial, a23550, trivial⟩

theorem a23552 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0588.g23552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23553 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0588.g23553 ⟨a23552, a23551, trivial, trivial, trivial⟩

theorem a23554 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0588.g23554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23555 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0588.g23555 ⟨a23554, a23553, trivial⟩

theorem a23556 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0588.g23556 ⟨a23555, trivial⟩

theorem a23557 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0588.g23557 ⟨a23556, trivial, trivial⟩

theorem a23558 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0588.g23558 ⟨trivial, trivial, trivial, trivial⟩

theorem a23559 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0588.g23559 ⟨trivial, a23558, trivial⟩

theorem a23560 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0589.g23560 ⟨a23559, trivial⟩

theorem a23561 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0589.g23561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23562 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0589.g23562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a23561, trivial⟩

theorem a23563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0589.g23563 ⟨a23562, trivial, trivial, trivial, trivial⟩

theorem a23564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23564 ⟨trivial, a23563, trivial⟩

theorem a23565 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0589.g23565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23566 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0589.g23566 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23567 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23567 ⟨trivial, a23566, trivial⟩

theorem a23568 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0589.g23568 ⟨trivial, a23567, trivial, trivial, trivial, trivial, a23565, trivial⟩

theorem a23569 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0589.g23569 ⟨a23568, a23564, trivial, trivial⟩

theorem a23570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0589.g23570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23571 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0589.g23571 ⟨trivial, trivial, trivial, trivial, a23570, trivial⟩

theorem a23572 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0589.g23572 ⟨a23571, a23569, trivial⟩

theorem a23573 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0589.g23573 ⟨a23572, trivial⟩

theorem a23574 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0589.g23574 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23575 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0589.g23575 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23576 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23576 ⟨trivial, a23575, trivial⟩

theorem a23577 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23577 ⟨trivial, a23576, trivial⟩

theorem a23578 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0589.g23578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23579 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0589.g23579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a23578, trivial⟩

theorem a23580 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0589.g23580 ⟨trivial, trivial, trivial, trivial, a23579, trivial⟩

theorem a23581 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0589.g23581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23582 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23582 ⟨trivial, a23581, trivial⟩

theorem a23583 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0589.g23583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23584 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0589.g23584 ⟨a23583, a23582, trivial, trivial, trivial, trivial, trivial, a23580, trivial⟩

theorem a23585 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0589.g23585 ⟨a23584, a23577, trivial, a23574, trivial, trivial⟩

theorem a23586 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23586 ⟨trivial, a23585, trivial⟩

theorem a23587 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0589.g23587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23588 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0589.g23588 ⟨a23587, trivial, trivial, trivial, trivial, trivial⟩

theorem a23589 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0589.g23589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23590 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23590 ⟨trivial, a23589, trivial⟩

theorem a23591 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0589.g23591 ⟨trivial, a23590, trivial, trivial, trivial, trivial, trivial⟩

theorem a23592 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23592 ⟨trivial, a23591, trivial⟩

theorem a23593 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0589.g23593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23594 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0589.g23594 ⟨a23593, a23592, trivial, trivial, trivial, trivial, trivial, a23588, trivial⟩

theorem a23595 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0589.g23595 ⟨a23594, a23586, trivial, trivial, trivial⟩

theorem a23596 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0589.g23596 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23597 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0589.g23597 ⟨trivial, a23596, trivial⟩

theorem a23598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0589.g23598 ⟨trivial, a23597, trivial, trivial, trivial, trivial⟩

theorem a23599 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0589.g23599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23600 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23600 ⟨trivial, a23599, trivial⟩

theorem a23601 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0590.g23601 ⟨trivial, a23600, trivial, trivial, trivial, trivial⟩

theorem a23602 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23602 ⟨trivial, a23601, trivial⟩

theorem a23603 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0590.g23603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23604 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0590.g23604 ⟨a23603, a23602, trivial, trivial, trivial, a23598, trivial⟩

theorem a23605 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0590.g23605 ⟨a23604, a23595, trivial⟩

theorem a23606 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0590.g23606 ⟨a23605, trivial⟩

theorem a23607 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0590.g23607 ⟨trivial, trivial, trivial⟩

theorem a23608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0590.g23608 ⟨trivial, a23607, trivial, trivial, trivial, trivial⟩

theorem a23609 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23609 ⟨trivial, a23608, trivial⟩

theorem a23610 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0590.g23610 ⟨trivial, a23609, trivial, trivial, trivial⟩

theorem a23611 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23611 ⟨trivial, a23610, trivial⟩

theorem a23612 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0590.g23612 ⟨a23611, trivial⟩

theorem a23613 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0590.g23613 ⟨a23612, a23606, a23573, a23560, trivial⟩

theorem a23614 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0590.g23614 ⟨a23613, a23557, trivial⟩

theorem a23615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0590.g23615 ⟨a23614, trivial⟩

theorem a23616 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0590.g23616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23617 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0590.g23617 ⟨a23616, trivial, trivial, trivial⟩

theorem a23618 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0590.g23618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0590.g23619 ⟨a23618, trivial, a23617, trivial⟩

theorem a23620 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0590.g23620 ⟨trivial, trivial, trivial, trivial⟩

theorem a23621 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0590.g23621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a23620, trivial⟩

theorem a23622 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0590.g23622 ⟨a23621, trivial, trivial, trivial, trivial⟩

theorem a23623 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23623 ⟨trivial, a23622, trivial⟩

theorem a23624 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0590.g23624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23625 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0590.g23625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23626 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23626 ⟨trivial, a23625, trivial⟩

theorem a23627 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0590.g23627 ⟨trivial, a23626, trivial, trivial, trivial, trivial, trivial, a23624, trivial⟩

theorem a23628 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0590.g23628 ⟨a23627, a23623, trivial, trivial, trivial⟩

theorem a23629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0590.g23629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23630 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0590.g23630 ⟨trivial, trivial, trivial, trivial, trivial, a23629, trivial⟩

theorem a23631 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0590.g23631 ⟨a23630, a23628, trivial⟩

theorem a23632 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23632 ⟨trivial, a23631, trivial⟩

theorem a23633 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0590.g23633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23634 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0590.g23634 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23635 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23635 ⟨trivial, a23634, trivial⟩

theorem a23636 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0590.g23636 ⟨trivial, a23635, trivial, trivial, trivial, trivial⟩

theorem a23637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0590.g23637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23638 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0590.g23638 ⟨trivial, a23637, trivial⟩

theorem a23639 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0590.g23639 ⟨trivial, a23638, a23636, trivial⟩

theorem a23640 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23640 ⟨trivial, a23639, trivial⟩

theorem a23641 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0591.g23641 ⟨trivial, a23640, trivial, trivial, trivial, trivial, trivial, trivial, a23633, trivial⟩

theorem a23642 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0591.g23642 ⟨a23641, a23632, trivial, trivial, trivial, a23619, trivial⟩

theorem a23643 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0591.g23643 ⟨a23642, trivial, trivial⟩

theorem a23644 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23644 ⟨trivial, a23643, trivial⟩

theorem a23645 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0591.g23645 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23646 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23646 ⟨trivial, a23645, trivial⟩

theorem a23647 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23647 ⟨trivial, a23646, trivial⟩

theorem a23648 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0591.g23648 ⟨trivial, a23647, trivial, trivial, trivial, trivial, trivial⟩

theorem a23649 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0591.g23649 ⟨a23648, trivial, trivial⟩

theorem a23650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0591.g23650 ⟨trivial, trivial, trivial⟩

theorem a23651 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23651 ⟨trivial, a23650, trivial⟩

theorem a23652 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0591.g23652 ⟨trivial, a23651, trivial, trivial⟩

theorem a23653 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0591.g23653 ⟨trivial, trivial, a23652, trivial⟩

theorem a23654 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0591.g23654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23655 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0591.g23655 ⟨trivial, trivial, trivial⟩

theorem a23656 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0591.g23656 ⟨trivial, trivial, a23655, trivial, trivial, trivial, trivial, a23654, trivial⟩

theorem a23657 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0591.g23657 ⟨a23656, trivial, trivial, trivial⟩

theorem a23658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0591.g23658 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23659 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0591.g23659 ⟨trivial, trivial, trivial, trivial, trivial, a23658, trivial⟩

theorem a23660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0591.g23660 ⟨a23659, a23657, trivial⟩

theorem a23661 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23661 ⟨trivial, a23660, trivial⟩

theorem a23662 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0591.g23662 ⟨trivial, trivial, trivial⟩

theorem a23663 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0591.g23663 ⟨trivial, a23662, trivial, trivial, trivial⟩

theorem a23664 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0591.g23664 ⟨trivial, trivial, a23663, trivial⟩

theorem a23665 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23665 ⟨trivial, a23664, trivial⟩

theorem a23666 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0591.g23666 ⟨trivial, a23665, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23667 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0591.g23667 ⟨a23666, a23661, trivial, trivial⟩

theorem a23668 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23668 ⟨trivial, a23667, trivial⟩

theorem a23669 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0591.g23669 ⟨trivial, trivial, trivial, trivial⟩

theorem a23670 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0591.g23670 ⟨trivial, trivial, trivial, trivial⟩

theorem a23671 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23671 ⟨trivial, a23670, trivial⟩

theorem a23672 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0591.g23672 ⟨trivial, a23671, trivial, trivial, trivial⟩

theorem a23673 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0591.g23673 ⟨a23672, trivial⟩

theorem a23674 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0591.g23674 ⟨trivial, trivial, trivial, trivial⟩

theorem a23675 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0591.g23675 ⟨trivial, a23674, trivial, trivial, trivial⟩

theorem a23676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0591.g23676 ⟨trivial, trivial, a23675, trivial⟩

theorem a23677 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0591.g23677 ⟨trivial, a23676, trivial⟩

theorem a23678 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0591.g23678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23679 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0591.g23679 ⟨a23678, a23677, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
