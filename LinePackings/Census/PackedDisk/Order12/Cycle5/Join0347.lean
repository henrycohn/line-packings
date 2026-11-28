module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1388
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1389
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1390
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1391
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0346

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a55520 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1388.g55520 ⟨a55519, a55518, trivial, a55516, trivial⟩

theorem a55521 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55521 ⟨trivial, a55520, trivial⟩

theorem a55522 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1388.g55522 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55523 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55523 ⟨trivial, a55522, trivial⟩

theorem a55524 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1388.g55524 ⟨trivial, a55523, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55525 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1388.g55525 ⟨a55524, a55521, trivial, trivial, a55514, trivial⟩

theorem a55526 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55526 ⟨trivial, a55525, trivial⟩

theorem a55527 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1388.g55527 ⟨a55526, a55507, trivial⟩

theorem a55528 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1388.g55528 ⟨trivial, trivial, trivial⟩

theorem a55529 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1388.g55529 ⟨trivial, trivial, trivial, trivial⟩

theorem a55530 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55530 ⟨trivial, a55529, trivial⟩

theorem a55531 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55531 ⟨trivial, a55530, trivial⟩

theorem a55532 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55532 ⟨trivial, a55531, trivial⟩

theorem a55533 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1388.g55533 ⟨trivial, a55532, trivial, trivial, trivial, trivial⟩

theorem a55534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1388.g55534 ⟨a55533, a55528, trivial, trivial⟩

theorem a55535 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1388.g55535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55536 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1388.g55536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1388.g55537 ⟨a55536, trivial⟩

theorem a55538 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55538 ⟨trivial, a55537, trivial⟩

theorem a55539 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55539 ⟨trivial, a55538, trivial⟩

theorem a55540 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55540 ⟨trivial, a55539, trivial⟩

theorem a55541 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1388.g55541 ⟨trivial, trivial, a55540, trivial⟩

theorem a55542 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1388.g55542 ⟨trivial, trivial, trivial, trivial⟩

theorem a55543 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1388.g55543 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55544 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1388.g55544 ⟨trivial, trivial, trivial, a55543, trivial⟩

theorem a55545 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1388.g55545 ⟨a55544, trivial⟩

theorem a55546 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55546 ⟨trivial, a55545, trivial⟩

theorem a55547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1388.g55547 ⟨trivial, a55546, a55542, trivial, trivial, trivial⟩

theorem a55548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1388.g55548 ⟨a55547, trivial, trivial⟩

theorem a55549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1388.g55549 ⟨trivial, trivial, trivial, trivial⟩

theorem a55550 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1388.g55550 ⟨a55549, a55548, trivial⟩

theorem a55551 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1388.g55551 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55552 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1388.g55552 ⟨a55551, a55550, trivial⟩

theorem a55553 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1388.g55553 ⟨trivial, trivial, trivial⟩

theorem a55554 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55554 ⟨trivial, a55553, trivial⟩

theorem a55555 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1388.g55555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55556 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1388.g55556 ⟨a55555, trivial, trivial, trivial, trivial⟩

theorem a55557 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55557 ⟨trivial, a55556, trivial⟩

theorem a55558 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1388.g55558 ⟨trivial, a55557, trivial⟩

theorem a55559 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1388.g55559 ⟨trivial, trivial, trivial⟩

theorem a55560 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55560 ⟨trivial, a55559, trivial⟩

theorem a55561 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1389.g55561 ⟨trivial, trivial, a55560, trivial, trivial, trivial, trivial⟩

theorem a55562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1389.g55562 ⟨a55561, a55558, trivial, trivial⟩

theorem a55563 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1389.g55563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55564 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1389.g55564 ⟨a55563, a55562, trivial⟩

theorem a55565 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1389.g55565 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55566 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1389.g55566 ⟨a55565, a55564, trivial⟩

theorem a55567 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55567 ⟨trivial, a55566, trivial⟩

theorem a55568 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1389.g55568 ⟨trivial, a55567, a55554, trivial⟩

theorem a55569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1389.g55569 ⟨trivial, trivial, trivial, trivial⟩

theorem a55570 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55570 ⟨trivial, a55569, trivial⟩

theorem a55571 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1389.g55571 ⟨trivial, trivial, a55570, trivial⟩

theorem a55572 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1389.g55572 ⟨trivial, trivial, trivial, trivial⟩

theorem a55573 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55573 ⟨trivial, a55572, trivial⟩

theorem a55574 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1389.g55574 ⟨trivial, a55573, trivial, trivial⟩

theorem a55575 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1389.g55575 ⟨trivial, trivial, trivial, trivial⟩

theorem a55576 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55576 ⟨trivial, a55575, trivial⟩

theorem a55577 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55577 ⟨trivial, a55576, trivial⟩

theorem a55578 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55578 ⟨trivial, a55577, trivial⟩

theorem a55579 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1389.g55579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55580 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1389.g55580 ⟨a55579, a55578, a55574, trivial, trivial, trivial, a55571, trivial⟩

theorem a55581 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1389.g55581 ⟨a55580, a55568, a55552, trivial⟩

theorem a55582 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55582 ⟨trivial, a55581, trivial⟩

theorem a55583 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1389.g55583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55584 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1389.g55584 ⟨trivial, a55583, trivial, trivial⟩

theorem a55585 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1389.g55585 ⟨trivial, trivial, trivial, trivial⟩

theorem a55586 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55586 ⟨trivial, a55585, trivial⟩

theorem a55587 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55587 ⟨trivial, a55586, trivial⟩

theorem a55588 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55588 ⟨trivial, a55587, trivial⟩

theorem a55589 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1389.g55589 ⟨trivial, a55588, trivial, trivial, trivial⟩

theorem a55590 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55590 ⟨trivial, a55589, trivial⟩

theorem a55591 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1389.g55591 ⟨trivial, a55590, trivial, trivial, trivial, trivial, trivial, a55584, trivial⟩

theorem a55592 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1389.g55592 ⟨a55591, a55582, a55541, a55535, a55534, trivial⟩

theorem a55593 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1389.g55593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55594 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1389.g55594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55595 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1389.g55595 ⟨trivial, trivial, a55594, trivial⟩

theorem a55596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1389.g55596 ⟨trivial, trivial, trivial⟩

theorem a55597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1389.g55597 ⟨trivial, trivial, trivial⟩

theorem a55598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1389.g55598 ⟨trivial, a55597, trivial⟩

theorem a55599 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1389.g55599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55600 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1390.g55600 ⟨a55599, trivial, trivial⟩

theorem a55601 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1390.g55601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1390.g55602 ⟨a55601, a55600, trivial⟩

theorem a55603 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55603 ⟨trivial, a55602, trivial⟩

theorem a55604 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55604 ⟨trivial, a55603, trivial⟩

theorem a55605 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1390.g55605 ⟨trivial, a55604, a55598, trivial⟩

theorem a55606 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1390.g55606 ⟨trivial, trivial, trivial, trivial⟩

theorem a55607 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55607 ⟨trivial, a55606, trivial⟩

theorem a55608 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1390.g55608 ⟨trivial, a55607, trivial, trivial⟩

theorem a55609 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1390.g55609 ⟨trivial, trivial, a55608, trivial, trivial, trivial, trivial, trivial⟩

theorem a55610 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1390.g55610 ⟨a55609, a55605, a55596, trivial⟩

theorem a55611 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1390.g55611 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55612 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1390.g55612 ⟨trivial, trivial, trivial, trivial⟩

theorem a55613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1390.g55613 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55614 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1390.g55614 ⟨a55613, trivial⟩

theorem a55615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55615 ⟨trivial, a55614, trivial⟩

theorem a55616 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55616 ⟨trivial, a55615, trivial⟩

theorem a55617 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1390.g55617 ⟨trivial, trivial, trivial⟩

theorem a55618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55618 ⟨trivial, a55617, trivial⟩

theorem a55619 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55619 ⟨trivial, a55618, trivial⟩

theorem a55620 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1390.g55620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55621 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1390.g55621 ⟨a55620, a55619, a55616, trivial⟩

theorem a55622 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55622 ⟨trivial, a55621, trivial⟩

theorem a55623 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1390.g55623 ⟨trivial, a55622, a55612, trivial⟩

theorem a55624 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1390.g55624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1390.g55625 ⟨a55624, trivial⟩

theorem a55626 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55626 ⟨trivial, a55625, trivial⟩

theorem a55627 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55627 ⟨trivial, a55626, trivial⟩

theorem a55628 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1390.g55628 ⟨trivial, trivial, trivial⟩

theorem a55629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55629 ⟨trivial, a55628, trivial⟩

theorem a55630 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1390.g55630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1390.g55631 ⟨a55630, trivial, trivial⟩

theorem a55632 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55632 ⟨trivial, a55631, trivial⟩

theorem a55633 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55633 ⟨trivial, a55632, trivial⟩

theorem a55634 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55634 ⟨trivial, a55633, trivial⟩

theorem a55635 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1390.g55635 ⟨trivial, a55634, a55629, trivial⟩

theorem a55636 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1390.g55636 ⟨trivial, trivial, trivial, trivial⟩

theorem a55637 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1390.g55637 ⟨trivial, trivial, a55636, trivial, trivial, trivial, trivial, trivial⟩

theorem a55638 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1390.g55638 ⟨a55637, a55635, a55627, trivial⟩

theorem a55639 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1390.g55639 ⟨trivial, a55638, trivial⟩

theorem a55640 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1391.g55640 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55641 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1391.g55641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55642 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55642 ⟨trivial, a55641, trivial⟩

theorem a55643 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1391.g55643 ⟨trivial, a55642, trivial, trivial⟩

theorem a55644 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1391.g55644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55645 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55645 ⟨trivial, a55644, trivial⟩

theorem a55646 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1391.g55646 ⟨trivial, a55645, a55643, trivial, trivial, trivial, trivial, a55640, trivial⟩

theorem a55647 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1391.g55647 ⟨a55646, a55639, a55623, a55611, a55610, trivial⟩

theorem a55648 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1391.g55648 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55649 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55649 ⟨trivial, a55648, trivial⟩

theorem a55650 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1391.g55650 ⟨a55649, a55647, trivial⟩

theorem a55651 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1391.g55651 ⟨trivial, trivial, trivial, trivial⟩

theorem a55652 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1391.g55652 ⟨trivial, trivial, trivial, trivial⟩

theorem a55653 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55653 ⟨trivial, a55652, trivial⟩

theorem a55654 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1391.g55654 ⟨trivial, a55653, trivial, trivial, trivial⟩

theorem a55655 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1391.g55655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55656 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1391.g55656 ⟨trivial, a55655, trivial, trivial⟩

theorem a55657 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55657 ⟨trivial, a55656, trivial⟩

theorem a55658 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block1391.g55658 ⟨trivial, a55657, a55654, trivial, trivial, a55651, trivial⟩

theorem a55659 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1391.g55659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55660 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1391.g55660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55661 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1391.g55661 ⟨trivial, trivial, a55660, trivial⟩

theorem a55662 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1391.g55662 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55663 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1391.g55663 ⟨trivial, trivial, a55662, trivial⟩

theorem a55664 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55664 ⟨trivial, a55663, trivial⟩

theorem a55665 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55665 ⟨trivial, a55664, trivial⟩

theorem a55666 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55666 ⟨trivial, a55665, trivial⟩

theorem a55667 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1391.g55667 ⟨trivial, a55666, trivial, trivial, trivial⟩

theorem a55668 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1391.g55668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55669 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1391.g55669 ⟨trivial, trivial, a55668, trivial, trivial⟩

theorem a55670 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55670 ⟨trivial, a55669, trivial⟩

theorem a55671 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1391.g55671 ⟨trivial, a55670, trivial, trivial, trivial, a55667, trivial⟩

theorem a55672 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55672 ⟨trivial, a55671, trivial⟩

theorem a55673 : GoodAt (mkPar 12 5) tab12 [9, 5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 11 2047 Block1391.g55673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55674 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 62 Block1391.g55674 ⟨a55673, a55672, a55661, a55659, trivial, trivial, trivial, trivial, trivial, a55658, trivial⟩

theorem a55675 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block1391.g55675 ⟨a55674, a55650, a55595, a55593, trivial, a55592, trivial⟩

theorem a55676 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1391.g55676 ⟨trivial, trivial, trivial⟩

theorem a55677 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1391.g55677 ⟨trivial, trivial, trivial, trivial⟩

theorem a55678 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1391.g55678 ⟨trivial, a55677, trivial⟩

theorem a55679 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1391.g55679 ⟨trivial, a55678, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
