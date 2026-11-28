module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2464
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2465
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2466
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2467
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0615

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a98560 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98560 ⟨trivial, a98559, trivial⟩

theorem a98561 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2464.g98561 ⟨a98560, a98544, trivial⟩

theorem a98562 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2464.g98562 ⟨trivial, trivial, trivial, trivial⟩

theorem a98563 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2464.g98563 ⟨a98562, trivial⟩

theorem a98564 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2464.g98564 ⟨trivial, a98563, trivial, trivial⟩

theorem a98565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98565 ⟨trivial, a98564, trivial⟩

theorem a98566 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2464.g98566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98567 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2464.g98567 ⟨trivial, trivial, trivial, trivial⟩

theorem a98568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2464.g98568 ⟨trivial, a98567, a98566, trivial, trivial⟩

theorem a98569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2464.g98569 ⟨a98568, a98565, trivial⟩

theorem a98570 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2464.g98570 ⟨trivial, trivial, trivial, trivial⟩

theorem a98571 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2464.g98571 ⟨a98570, a98569, trivial⟩

theorem a98572 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2464.g98572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98573 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2464.g98573 ⟨trivial, trivial, a98572, trivial, trivial⟩

theorem a98574 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2464.g98574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98575 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2464.g98575 ⟨a98574, a98573, trivial, trivial, trivial, trivial⟩

theorem a98576 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2464.g98576 ⟨a98575, a98571, trivial⟩

theorem a98577 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2464.g98577 ⟨trivial, trivial, trivial, trivial⟩

theorem a98578 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98578 ⟨trivial, a98577, trivial⟩

theorem a98579 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98579 ⟨trivial, a98578, trivial⟩

theorem a98580 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2464.g98580 ⟨trivial, trivial, trivial⟩

theorem a98581 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98581 ⟨trivial, a98580, trivial⟩

theorem a98582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2464.g98582 ⟨trivial, a98581, trivial, trivial⟩

theorem a98583 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98583 ⟨trivial, a98582, trivial⟩

theorem a98584 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98584 ⟨trivial, a98583, trivial⟩

theorem a98585 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98585 ⟨trivial, a98584, trivial⟩

theorem a98586 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2464.g98586 ⟨trivial, a98585, trivial, a98579, trivial⟩

theorem a98587 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2464.g98587 ⟨trivial, trivial, trivial, trivial⟩

theorem a98588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98588 ⟨trivial, a98587, trivial⟩

theorem a98589 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98589 ⟨trivial, a98588, trivial⟩

theorem a98590 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2464.g98590 ⟨trivial, a98589, trivial, trivial⟩

theorem a98591 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98591 ⟨trivial, a98590, trivial⟩

theorem a98592 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98592 ⟨trivial, a98591, trivial⟩

theorem a98593 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98593 ⟨trivial, a98592, trivial⟩

theorem a98594 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2464.g98594 ⟨trivial, a98593, a98586, trivial, trivial⟩

theorem a98595 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2464.g98595 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98596 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98596 ⟨trivial, a98595, trivial⟩

theorem a98597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2464.g98597 ⟨trivial, a98596, trivial, trivial⟩

theorem a98598 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2464.g98598 ⟨trivial, a98597, trivial⟩

theorem a98599 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2464.g98599 ⟨trivial, trivial, a98598, trivial⟩

theorem a98600 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2465.g98600 ⟨trivial, trivial, trivial, trivial⟩

theorem a98601 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98601 ⟨trivial, a98600, trivial⟩

theorem a98602 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2465.g98602 ⟨trivial, a98601, trivial, trivial, trivial⟩

theorem a98603 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2465.g98603 ⟨trivial, trivial, trivial, trivial⟩

theorem a98604 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98604 ⟨trivial, a98603, trivial⟩

theorem a98605 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2465.g98605 ⟨trivial, a98604, trivial, a98602, trivial, trivial⟩

theorem a98606 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2465.g98606 ⟨trivial, trivial, trivial⟩

theorem a98607 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98607 ⟨trivial, a98606, trivial⟩

theorem a98608 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98608 ⟨trivial, a98607, trivial⟩

theorem a98609 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2465.g98609 ⟨trivial, a98608, trivial, trivial, trivial⟩

theorem a98610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 6, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2465.g98610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98611 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2465.g98611 ⟨trivial, trivial, a98610, trivial⟩

theorem a98612 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2465.g98612 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2465.g98613 ⟨a98612, a98611, trivial, trivial⟩

theorem a98614 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98614 ⟨trivial, a98613, trivial⟩

theorem a98615 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2465.g98615 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98616 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2465.g98616 ⟨a98615, a98614, trivial⟩

theorem a98617 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98617 ⟨trivial, a98616, trivial⟩

theorem a98618 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2465.g98618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98619 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2465.g98619 ⟨a98618, a98617, a98609, a98605, trivial, trivial, trivial, a98599, trivial⟩

theorem a98620 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2465.g98620 ⟨a98619, a98594, a98576, trivial⟩

theorem a98621 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2465.g98621 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98622 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2465.g98622 ⟨trivial, trivial, trivial, trivial⟩

theorem a98623 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2465.g98623 ⟨trivial, trivial, a98622, trivial⟩

theorem a98624 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2465.g98624 ⟨trivial, trivial, trivial, trivial⟩

theorem a98625 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98625 ⟨trivial, a98624, trivial⟩

theorem a98626 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2465.g98626 ⟨trivial, a98625, a98623, trivial, trivial⟩

theorem a98627 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2465.g98627 ⟨trivial, trivial, trivial⟩

theorem a98628 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2465.g98628 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98629 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2465.g98629 ⟨a98628, trivial, trivial⟩

theorem a98630 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98630 ⟨trivial, a98629, trivial⟩

theorem a98631 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98631 ⟨trivial, a98630, trivial⟩

theorem a98632 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98632 ⟨trivial, a98631, trivial⟩

theorem a98633 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2465.g98633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98634 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2465.g98634 ⟨a98633, a98632, a98627, trivial⟩

theorem a98635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2465.g98635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98636 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2465.g98636 ⟨trivial, a98635, trivial⟩

theorem a98637 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2465.g98637 ⟨a98636, trivial⟩

theorem a98638 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2465.g98638 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98639 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2465.g98639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98640 : GoodAt (mkPar 12 5) tab12 [1, 2, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98640 ⟨trivial, a98639, trivial⟩

theorem a98641 : GoodAt (mkPar 12 5) tab12 [2, 5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2466.g98641 ⟨trivial, a98640, a98638, trivial⟩

theorem a98642 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2466.g98642 ⟨a98641, a98637, a98634, trivial⟩

theorem a98643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2466.g98643 ⟨trivial, trivial, trivial, trivial⟩

theorem a98644 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2466.g98644 ⟨a98643, trivial⟩

theorem a98645 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2466.g98645 ⟨trivial, a98644, trivial, trivial⟩

theorem a98646 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98646 ⟨trivial, a98645, trivial⟩

theorem a98647 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2466.g98647 ⟨trivial, trivial, trivial, trivial⟩

theorem a98648 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2466.g98648 ⟨trivial, a98647, trivial, trivial, trivial⟩

theorem a98649 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2466.g98649 ⟨a98648, a98646, trivial⟩

theorem a98650 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2466.g98650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98651 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2466.g98651 ⟨trivial, a98650, trivial, trivial⟩

theorem a98652 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2466.g98652 ⟨a98651, a98649, trivial⟩

theorem a98653 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2466.g98653 ⟨trivial, trivial, trivial⟩

theorem a98654 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2466.g98654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98655 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2466.g98655 ⟨trivial, trivial, trivial⟩

theorem a98656 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98656 ⟨trivial, a98655, trivial⟩

theorem a98657 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2466.g98657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98658 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2466.g98658 ⟨a98657, a98656, a98654, trivial, trivial, a98653, trivial⟩

theorem a98659 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2466.g98659 ⟨a98658, a98652, trivial⟩

theorem a98660 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2466.g98660 ⟨trivial, trivial, trivial, trivial⟩

theorem a98661 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98661 ⟨trivial, a98660, trivial⟩

theorem a98662 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98662 ⟨trivial, a98661, trivial⟩

theorem a98663 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2466.g98663 ⟨trivial, trivial, a98662, trivial⟩

theorem a98664 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2466.g98664 ⟨trivial, trivial, trivial⟩

theorem a98665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98665 ⟨trivial, a98664, trivial⟩

theorem a98666 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2466.g98666 ⟨trivial, a98665, trivial, trivial⟩

theorem a98667 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98667 ⟨trivial, a98666, trivial⟩

theorem a98668 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98668 ⟨trivial, a98667, trivial⟩

theorem a98669 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98669 ⟨trivial, a98668, trivial⟩

theorem a98670 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2466.g98670 ⟨trivial, a98669, a98663, trivial, trivial⟩

theorem a98671 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2466.g98671 ⟨trivial, trivial, trivial, trivial⟩

theorem a98672 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2466.g98672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98673 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2466.g98673 ⟨a98672, trivial, trivial, trivial⟩

theorem a98674 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2466.g98674 ⟨trivial, a98673, trivial⟩

theorem a98675 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2466.g98675 ⟨trivial, a98674, trivial, a98671, trivial⟩

theorem a98676 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2466.g98676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98677 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2466.g98677 ⟨a98676, a98675, trivial⟩

theorem a98678 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2466.g98678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98679 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2466.g98679 ⟨trivial, trivial, trivial, a98678, trivial⟩

theorem a98680 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2467.g98680 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98681 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2467.g98681 ⟨a98680, trivial⟩

theorem a98682 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98682 ⟨trivial, a98681, trivial⟩

theorem a98683 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2467.g98683 ⟨trivial, trivial, a98682, trivial, trivial⟩

theorem a98684 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2467.g98684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98685 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2467.g98685 ⟨a98684, a98683, a98679, trivial, trivial, trivial⟩

theorem a98686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2467.g98686 ⟨a98685, a98677, trivial, trivial⟩

theorem a98687 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2467.g98687 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98688 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2467.g98688 ⟨trivial, trivial, a98687, trivial⟩

theorem a98689 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2467.g98689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98690 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2467.g98690 ⟨a98689, a98688, trivial, trivial, trivial, trivial⟩

theorem a98691 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2467.g98691 ⟨a98690, a98686, trivial⟩

theorem a98692 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2467.g98692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98693 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2467.g98693 ⟨a98692, trivial, trivial, trivial⟩

theorem a98694 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2467.g98694 ⟨trivial, trivial, a98693, trivial⟩

theorem a98695 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2467.g98695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98696 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98696 ⟨trivial, a98695, trivial⟩

theorem a98697 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98697 ⟨trivial, a98696, trivial⟩

theorem a98698 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98698 ⟨trivial, a98697, trivial⟩

theorem a98699 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2467.g98699 ⟨trivial, trivial, a98698, trivial, trivial⟩

theorem a98700 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2467.g98700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98701 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2467.g98701 ⟨a98700, trivial, a98699, trivial, trivial, a98694, trivial⟩

theorem a98702 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2467.g98702 ⟨a98701, a98691, trivial⟩

theorem a98703 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98703 ⟨trivial, a98702, trivial⟩

theorem a98704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2467.g98704 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98705 ⟨trivial, a98704, trivial⟩

theorem a98706 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2467.g98706 ⟨trivial, a98705, trivial, trivial⟩

theorem a98707 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98707 ⟨trivial, a98706, trivial⟩

theorem a98708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2467.g98708 ⟨trivial, trivial, trivial⟩

theorem a98709 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98709 ⟨trivial, a98708, trivial⟩

theorem a98710 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2467.g98710 ⟨trivial, a98709, a98707, trivial⟩

theorem a98711 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2467.g98711 ⟨trivial, trivial, trivial, trivial⟩

theorem a98712 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98712 ⟨trivial, a98711, trivial⟩

theorem a98713 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2467.g98713 ⟨trivial, a98712, trivial, trivial, trivial⟩

theorem a98714 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2467.g98714 ⟨trivial, trivial, trivial, trivial⟩

theorem a98715 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2467.g98715 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2467.g98716 ⟨a98715, a98714, trivial, trivial⟩

theorem a98717 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98717 ⟨trivial, a98716, trivial⟩

theorem a98718 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2467.g98718 ⟨trivial, trivial, trivial, trivial⟩

theorem a98719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2467.g98719 ⟨trivial, a98718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
