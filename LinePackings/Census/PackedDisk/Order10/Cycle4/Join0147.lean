module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0588
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0589
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0590
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0591
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0141
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0142
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0145
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0146

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a23520 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0588.g23520 ⟨trivial, trivial, trivial, trivial⟩

theorem a23521 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0588.g23521 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23522 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23522 ⟨trivial, a23521, trivial⟩

theorem a23523 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0588.g23523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23524 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0588.g23524 ⟨a23523, a23522, a23520, trivial⟩

theorem a23525 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0588.g23525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23526 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0588.g23526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23527 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23527 ⟨trivial, a23526, trivial⟩

theorem a23528 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0588.g23528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23529 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0588.g23529 ⟨a23528, a23527, a23525, trivial⟩

theorem a23530 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23530 ⟨trivial, a23529, trivial⟩

theorem a23531 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0588.g23531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23532 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0588.g23532 ⟨a23531, a23530, trivial, a23524, trivial⟩

theorem a23533 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23533 ⟨trivial, a23532, trivial⟩

theorem a23534 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0588.g23534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23535 : GoodAt (mkPar 10 4) tab10 [0, 7, 7, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0588.g23535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23536 : GoodAt (mkPar 10 4) tab10 [7, 7, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0588.g23536 ⟨a23535, trivial⟩

theorem a23537 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block0588.g23537 ⟨a23536, trivial, trivial, trivial, trivial, trivial, trivial, a23534, trivial⟩

theorem a23538 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0588.g23538 ⟨a23537, a23533, a23519, a23518, trivial, trivial, trivial, a23513, trivial⟩

theorem a23539 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0588.g23539 ⟨a23538, a23505, a23461, a23456, a23450, trivial⟩

theorem a23540 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0588.g23540 ⟨trivial, trivial, trivial, trivial⟩

theorem a23541 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0588.g23541 ⟨trivial, trivial, trivial, trivial⟩

theorem a23542 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23542 ⟨trivial, a23541, trivial⟩

theorem a23543 : GoodAt (mkPar 10 4) tab10 [0, 1, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0588.g23543 ⟨trivial, a23542, trivial, trivial, a23540, trivial⟩

theorem a23544 : GoodAt (mkPar 10 4) tab10 [1, 6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23544 ⟨trivial, a23543, trivial⟩

theorem a23545 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0588.g23545 ⟨a23544, a23539, trivial⟩

theorem a23546 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0588.g23546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23547 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0588.g23547 ⟨trivial, trivial, trivial, a23546, trivial⟩

theorem a23548 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23548 ⟨trivial, a23547, trivial⟩

theorem a23549 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23549 ⟨trivial, a23548, trivial⟩

theorem a23550 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0588.g23550 ⟨trivial, a23549, trivial, trivial⟩

theorem a23551 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0588.g23551 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23552 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0588.g23552 ⟨trivial, trivial, trivial⟩

theorem a23553 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0588.g23553 ⟨trivial, trivial, a23552, trivial⟩

theorem a23554 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0588.g23554 ⟨trivial, trivial, trivial, trivial⟩

theorem a23555 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23555 ⟨trivial, a23554, trivial⟩

theorem a23556 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0588.g23556 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23557 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23557 ⟨trivial, a23556, trivial⟩

theorem a23558 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0588.g23558 ⟨trivial, a23557, trivial⟩

theorem a23559 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0588.g23559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23560 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0589.g23560 ⟨a23559, a23558, a23555, trivial⟩

theorem a23561 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0589.g23561 ⟨trivial, a23560, trivial⟩

theorem a23562 : GoodAt (mkPar 10 4) tab10 [0, 8, 5, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0589.g23562 ⟨trivial, trivial, trivial, trivial⟩

theorem a23563 : GoodAt (mkPar 10 4) tab10 [8, 5, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0589.g23563 ⟨a23562, trivial⟩

theorem a23564 : GoodAt (mkPar 10 4) tab10 [5, 0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block0589.g23564 ⟨a23563, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23565 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0589.g23565 ⟨a23564, a23561, a23553, a23551, trivial, a23550, trivial⟩

theorem a23566 : GoodAt (mkPar 10 4) tab10 [3, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0589.g23566 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23567 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0589.g23567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23568 : GoodAt (mkPar 10 4) tab10 [1, 5, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0589.g23568 ⟨trivial, trivial, a23567, trivial⟩

theorem a23569 : GoodAt (mkPar 10 4) tab10 [0, 2, 5, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0589.g23569 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23570 : GoodAt (mkPar 10 4) tab10 [2, 5, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0589.g23570 ⟨trivial, a23569, trivial⟩

theorem a23571 : GoodAt (mkPar 10 4) tab10 [5, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0589.g23571 ⟨trivial, a23570, a23568, trivial, trivial⟩

theorem a23572 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0589.g23572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23573 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0589.g23573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23574 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0589.g23574 ⟨trivial, a23573, trivial⟩

theorem a23575 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0589.g23575 ⟨trivial, a23574, trivial, trivial, a23572, trivial⟩

theorem a23576 : GoodAt (mkPar 10 4) tab10 [6, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0589.g23576 ⟨trivial, trivial, a23575, trivial⟩

theorem a23577 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0589.g23577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23578 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0589.g23578 ⟨trivial, a23577, trivial⟩

theorem a23579 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0589.g23579 ⟨trivial, a23578, trivial⟩

theorem a23580 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0589.g23580 ⟨trivial, a23579, trivial, trivial, trivial⟩

theorem a23581 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0589.g23581 ⟨trivial, trivial, trivial, trivial⟩

theorem a23582 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0589.g23582 ⟨trivial, trivial, a23581, trivial⟩

theorem a23583 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0589.g23583 ⟨trivial, trivial, trivial, trivial⟩

theorem a23584 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0589.g23584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23585 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0589.g23585 ⟨a23584, a23583, trivial⟩

theorem a23586 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0589.g23586 ⟨trivial, trivial, trivial⟩

theorem a23587 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0589.g23587 ⟨trivial, a23586, trivial, trivial⟩

theorem a23588 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0589.g23588 ⟨trivial, trivial, trivial⟩

theorem a23589 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0589.g23589 ⟨trivial, a23588, trivial⟩

theorem a23590 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0589.g23590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23591 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0589.g23591 ⟨a23590, a23589, a23587, a23585, trivial⟩

theorem a23592 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0589.g23592 ⟨trivial, a23591, trivial⟩

theorem a23593 : GoodAt (mkPar 10 4) tab10 [0, 7, 5, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0589.g23593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23594 : GoodAt (mkPar 10 4) tab10 [7, 5, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0589.g23594 ⟨a23593, trivial⟩

theorem a23595 : GoodAt (mkPar 10 4) tab10 [5, 0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block0589.g23595 ⟨a23594, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23596 : GoodAt (mkPar 10 4) tab10 [0, 7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0589.g23596 ⟨a23595, a23592, a23582, trivial, trivial, a23580, trivial⟩

theorem a23597 : GoodAt (mkPar 10 4) tab10 [7, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0589.g23597 ⟨trivial, a23596, trivial⟩

theorem a23598 : GoodAt (mkPar 10 4) tab10 [0, 8, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0589.g23598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23599 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 7, 8, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0589.g23599 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23600 : GoodAt (mkPar 10 4) tab10 [5, 0, 7, 8, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0590.g23600 ⟨a23599, trivial⟩

theorem a23601 : GoodAt (mkPar 10 4) tab10 [0, 7, 8, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block0590.g23601 ⟨a23600, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23602 : GoodAt (mkPar 10 4) tab10 [7, 8, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0590.g23602 ⟨a23601, trivial⟩

theorem a23603 : GoodAt (mkPar 10 4) tab10 [8, 7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block0590.g23603 ⟨a23602, trivial, trivial, trivial, trivial, trivial, trivial, a23598, trivial⟩

theorem a23604 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 22 Block0590.g23604 ⟨a23603, a23597, a23576, a23571, trivial, a23566, trivial, trivial, a23565, trivial⟩

theorem a23605 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0590.g23605 ⟨a23604, a23545, a23420, a23395, trivial, trivial, trivial, a23389, trivial⟩

theorem a23606 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0590.g23606 ⟨a23605, a23282, a22761, a22708, a22690, trivial⟩

theorem a23607 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0590.g23607 ⟨trivial, trivial, trivial⟩

theorem a23608 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0590.g23608 ⟨trivial, trivial, trivial⟩

theorem a23609 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0590.g23609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23610 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0590.g23610 ⟨a23609, trivial, a23608, trivial⟩

theorem a23611 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0590.g23611 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23612 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0590.g23612 ⟨trivial, trivial, trivial, trivial, trivial, a23611, trivial⟩

theorem a23613 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block0590.g23613 ⟨a23612, trivial, trivial, trivial, trivial, a23610, trivial⟩

theorem a23614 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0590.g23614 ⟨a23613, a23607, trivial, trivial⟩

theorem a23615 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0590.g23615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23616 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0590.g23616 ⟨trivial, a23615, trivial⟩

theorem a23617 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0590.g23617 ⟨a23616, trivial⟩

theorem a23618 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0590.g23618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23619 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0590.g23619 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23620 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0590.g23620 ⟨trivial, a23619, trivial⟩

theorem a23621 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0590.g23621 ⟨trivial, a23620, a23618, trivial⟩

theorem a23622 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0590.g23622 ⟨a23621, a23617, a23614, trivial⟩

theorem a23623 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0590.g23623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23624 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0590.g23624 ⟨a23623, trivial, trivial, trivial⟩

theorem a23625 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0590.g23625 ⟨trivial, trivial, trivial, trivial⟩

theorem a23626 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0590.g23626 ⟨a23625, trivial, a23624, trivial⟩

theorem a23627 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0590.g23627 ⟨trivial, trivial, trivial⟩

theorem a23628 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0590.g23628 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23629 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0590.g23629 ⟨a23628, a23627, a23626, trivial⟩

theorem a23630 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0590.g23630 ⟨trivial, trivial, trivial⟩

theorem a23631 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0590.g23631 ⟨trivial, trivial, trivial, trivial⟩

theorem a23632 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0590.g23632 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23633 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0590.g23633 ⟨a23632, trivial, trivial, trivial, a23631, trivial⟩

theorem a23634 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0590.g23634 ⟨a23633, trivial, a23630, trivial⟩

theorem a23635 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0590.g23635 ⟨trivial, trivial, trivial, trivial⟩

theorem a23636 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0590.g23636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23637 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0590.g23637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23638 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0590.g23638 ⟨a23637, trivial, trivial, trivial, a23636, trivial⟩

theorem a23639 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0590.g23639 ⟨a23638, trivial, a23635, trivial⟩

theorem a23640 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0591.g23640 ⟨trivial, a23639, trivial⟩

theorem a23641 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0591.g23641 ⟨trivial, trivial, trivial, trivial⟩

theorem a23642 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0591.g23642 ⟨a23641, a23640, a23634, trivial⟩

theorem a23643 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0591.g23643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23644 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0591.g23644 ⟨a23643, trivial, trivial, trivial, trivial, trivial⟩

theorem a23645 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0591.g23645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23646 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0591.g23646 ⟨a23645, trivial, trivial, trivial, a23644, trivial⟩

theorem a23647 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0591.g23647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23648 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0591.g23648 ⟨a23647, trivial, a23646, trivial⟩

theorem a23649 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0591.g23649 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23650 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0591.g23650 ⟨trivial, a23649, trivial⟩

theorem a23651 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0591.g23651 ⟨trivial, a23650, trivial⟩

theorem a23652 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0591.g23652 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23653 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0591.g23653 ⟨trivial, trivial, a23652, a23651, trivial⟩

theorem a23654 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0591.g23654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23655 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0591.g23655 ⟨trivial, trivial, trivial, a23654, trivial⟩

theorem a23656 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0591.g23656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23657 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0591.g23657 ⟨trivial, a23656, trivial⟩

theorem a23658 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0591.g23658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23659 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0591.g23659 ⟨a23658, a23657, trivial, trivial, trivial, trivial, a23655, trivial⟩

theorem a23660 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block0591.g23660 ⟨a23659, trivial, a23653, a23648, trivial⟩

theorem a23661 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0591.g23661 ⟨trivial, trivial, trivial, trivial⟩

theorem a23662 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0591.g23662 ⟨trivial, trivial, a23661, trivial⟩

theorem a23663 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0591.g23663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23664 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0591.g23664 ⟨a23663, trivial, trivial, trivial, trivial⟩

theorem a23665 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0591.g23665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23666 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0591.g23666 ⟨a23665, trivial, trivial, trivial, trivial⟩

theorem a23667 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0591.g23667 ⟨trivial, a23666, trivial⟩

theorem a23668 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0591.g23668 ⟨trivial, a23667, a23664, trivial⟩

theorem a23669 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0591.g23669 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23670 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0591.g23670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23671 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0591.g23671 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23672 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0591.g23672 ⟨trivial, trivial, trivial, trivial, trivial, a23671, trivial⟩

theorem a23673 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0591.g23673 ⟨a23672, a23670, a23669, trivial⟩

theorem a23674 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0591.g23674 ⟨trivial, a23673, trivial⟩

theorem a23675 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0591.g23675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23676 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0591.g23676 ⟨trivial, trivial, trivial, a23675, trivial⟩

theorem a23677 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0591.g23677 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23678 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0591.g23678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23679 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0591.g23679 ⟨trivial, a23678, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
