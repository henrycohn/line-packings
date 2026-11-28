module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2240
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2241
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2242
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2243
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0554
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0555
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0557
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0558
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0559

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a89600 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2240.g89600 ⟨a89599, a89597, trivial⟩

theorem a89601 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2240.g89601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89602 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2240.g89602 ⟨a89601, trivial, trivial⟩

theorem a89603 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89603 ⟨trivial, a89602, trivial⟩

theorem a89604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2240.g89604 ⟨trivial, trivial, trivial, trivial⟩

theorem a89605 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2240.g89605 ⟨trivial, trivial, trivial, trivial, trivial, a89604, trivial⟩

theorem a89606 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2240.g89606 ⟨a89605, a89603, a89600, trivial⟩

theorem a89607 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89607 ⟨trivial, a89606, trivial⟩

theorem a89608 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2240.g89608 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89609 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2240.g89609 ⟨trivial, trivial, trivial, trivial⟩

theorem a89610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89610 ⟨trivial, a89609, trivial⟩

theorem a89611 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89611 ⟨trivial, a89610, trivial⟩

theorem a89612 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2240.g89612 ⟨trivial, a89611, trivial, trivial⟩

theorem a89613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2240.g89613 ⟨trivial, trivial, trivial, trivial⟩

theorem a89614 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89614 ⟨trivial, a89613, trivial⟩

theorem a89615 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2240.g89615 ⟨trivial, a89614, trivial, a89612, trivial⟩

theorem a89616 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89616 ⟨trivial, a89615, trivial⟩

theorem a89617 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2240.g89617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89618 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2240.g89618 ⟨a89617, a89616, trivial, trivial, trivial, trivial, trivial, trivial, a89608, trivial⟩

theorem a89619 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2240.g89619 ⟨a89618, a89607, a89595, a89593, trivial⟩

theorem a89620 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2240.g89620 ⟨trivial, trivial, trivial, trivial⟩

theorem a89621 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2240.g89621 ⟨trivial, trivial, trivial, trivial⟩

theorem a89622 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2240.g89622 ⟨trivial, trivial, a89621, trivial⟩

theorem a89623 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2240.g89623 ⟨trivial, trivial, trivial, trivial⟩

theorem a89624 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89624 ⟨trivial, a89623, trivial⟩

theorem a89625 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2240.g89625 ⟨trivial, a89624, a89622, a89620, trivial⟩

theorem a89626 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2240.g89626 ⟨trivial, trivial, trivial, trivial⟩

theorem a89627 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2240.g89627 ⟨trivial, trivial, trivial, trivial⟩

theorem a89628 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89628 ⟨trivial, a89627, trivial⟩

theorem a89629 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2240.g89629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89630 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89630 ⟨trivial, a89629, trivial⟩

theorem a89631 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2240.g89631 ⟨trivial, a89630, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89632 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2240.g89632 ⟨a89631, a89628, trivial, a89626, trivial⟩

theorem a89633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2240.g89633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2240.g89634 ⟨a89633, trivial, trivial⟩

theorem a89635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2240.g89635 ⟨trivial, trivial, trivial⟩

theorem a89636 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2240.g89636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2240.g89637 ⟨a89636, a89635, trivial⟩

theorem a89638 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2240.g89638 ⟨trivial, a89637, trivial⟩

theorem a89639 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2240.g89639 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89640 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2241.g89640 ⟨a89639, a89638, a89634, trivial⟩

theorem a89641 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2241.g89641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2241.g89642 ⟨a89641, trivial, trivial⟩

theorem a89643 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2241.g89643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89644 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2241.g89644 ⟨a89643, a89642, trivial⟩

theorem a89645 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2241.g89645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89646 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2241.g89646 ⟨a89645, trivial, trivial⟩

theorem a89647 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2241.g89647 ⟨trivial, a89646, trivial⟩

theorem a89648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2241.g89648 ⟨trivial, trivial, trivial, trivial⟩

theorem a89649 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2241.g89649 ⟨trivial, trivial, trivial, trivial⟩

theorem a89650 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block2241.g89650 ⟨trivial, trivial, a89649, trivial, trivial, a89648, trivial⟩

theorem a89651 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2241.g89651 ⟨a89650, a89647, a89644, trivial⟩

theorem a89652 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2241.g89652 ⟨trivial, a89651, trivial⟩

theorem a89653 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2241.g89653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89654 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2241.g89654 ⟨trivial, trivial, trivial, trivial⟩

theorem a89655 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2241.g89655 ⟨trivial, trivial, trivial, a89654, trivial⟩

theorem a89656 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2241.g89656 ⟨trivial, a89655, trivial⟩

theorem a89657 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2241.g89657 ⟨trivial, a89656, trivial, trivial, trivial, trivial, a89653, trivial⟩

theorem a89658 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2241.g89658 ⟨a89657, a89652, trivial, a89640, trivial⟩

theorem a89659 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2241.g89659 ⟨trivial, a89658, trivial⟩

theorem a89660 : GoodAt (mkPar 12 5) tab12 [2, 6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2241.g89660 ⟨trivial, trivial, trivial, trivial⟩

theorem a89661 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2241.g89661 ⟨a89660, a89659, a89632, trivial⟩

theorem a89662 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2241.g89662 ⟨trivial, trivial, trivial⟩

theorem a89663 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2241.g89663 ⟨trivial, trivial, trivial, trivial⟩

theorem a89664 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2241.g89664 ⟨trivial, a89663, trivial⟩

theorem a89665 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2241.g89665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89666 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2241.g89666 ⟨a89665, a89664, trivial⟩

theorem a89667 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2241.g89667 ⟨trivial, a89666, trivial⟩

theorem a89668 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2241.g89668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89669 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2241.g89669 ⟨a89668, a89667, a89662, trivial⟩

theorem a89670 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2241.g89670 ⟨trivial, trivial, trivial, trivial⟩

theorem a89671 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2241.g89671 ⟨trivial, trivial, trivial, trivial⟩

theorem a89672 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2241.g89672 ⟨a89671, trivial, trivial⟩

theorem a89673 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2241.g89673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89674 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2241.g89674 ⟨a89673, trivial, trivial, trivial, trivial, trivial⟩

theorem a89675 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2241.g89675 ⟨a89674, a89672, trivial⟩

theorem a89676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2241.g89676 ⟨trivial, trivial, trivial⟩

theorem a89677 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2241.g89677 ⟨trivial, a89676, trivial⟩

theorem a89678 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2241.g89678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2241.g89679 ⟨a89678, a89677, a89675, trivial⟩

theorem a89680 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89680 ⟨trivial, a89679, trivial⟩

theorem a89681 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89681 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89682 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2242.g89682 ⟨trivial, trivial, trivial, trivial⟩

theorem a89683 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2242.g89683 ⟨trivial, trivial, trivial, a89682, trivial⟩

theorem a89684 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89684 ⟨trivial, a89683, trivial⟩

theorem a89685 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2242.g89685 ⟨trivial, a89684, trivial, trivial, trivial, trivial, trivial, a89681, trivial⟩

theorem a89686 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2242.g89686 ⟨a89685, a89680, a89670, a89669, trivial⟩

theorem a89687 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89687 ⟨trivial, a89686, trivial⟩

theorem a89688 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89689 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89690 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89690 ⟨trivial, a89689, trivial⟩

theorem a89691 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2242.g89691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89692 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2242.g89692 ⟨a89691, a89690, trivial, trivial, a89688, trivial⟩

theorem a89693 : GoodAt (mkPar 12 5) tab12 [4, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89693 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89694 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89695 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2242.g89695 ⟨trivial, trivial, a89694, trivial⟩

theorem a89696 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89697 : GoodAt (mkPar 12 5) tab12 [2, 6, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89697 ⟨trivial, a89696, trivial⟩

theorem a89698 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2242.g89698 ⟨trivial, a89697, a89695, trivial, trivial⟩

theorem a89699 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89700 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89701 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89701 ⟨trivial, a89700, trivial⟩

theorem a89702 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2242.g89702 ⟨trivial, a89701, trivial, trivial, a89699, trivial⟩

theorem a89703 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2242.g89703 ⟨trivial, trivial, trivial, trivial⟩

theorem a89704 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89704 ⟨trivial, a89703, trivial⟩

theorem a89705 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2242.g89705 ⟨trivial, a89704, trivial, trivial, trivial⟩

theorem a89706 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2242.g89706 ⟨trivial, trivial, trivial, trivial⟩

theorem a89707 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2242.g89707 ⟨trivial, trivial, trivial, a89706, trivial⟩

theorem a89708 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89708 ⟨trivial, a89707, trivial⟩

theorem a89709 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2242.g89709 ⟨trivial, a89708, trivial, trivial, a89705, trivial⟩

theorem a89710 : GoodAt (mkPar 12 5) tab12 [1, 7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89710 ⟨trivial, a89709, trivial⟩

theorem a89711 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2242.g89711 ⟨trivial, a89710, a89702, trivial⟩

theorem a89712 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89713 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89714 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89714 ⟨trivial, a89713, trivial⟩

theorem a89715 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2242.g89715 ⟨trivial, a89714, trivial, trivial, a89712, trivial⟩

theorem a89716 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2242.g89716 ⟨trivial, a89715, trivial⟩

theorem a89717 : GoodAt (mkPar 12 5) tab12 [6, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2242.g89717 ⟨trivial, trivial, trivial, trivial⟩

theorem a89718 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 7, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2242.g89718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89719 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 7, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2242.g89719 ⟨a89718, trivial⟩

theorem a89720 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2243.g89720 ⟨a89719, trivial, trivial, trivial, trivial, trivial⟩

theorem a89721 : GoodAt (mkPar 12 5) tab12 [1, 7, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2243.g89721 ⟨a89720, trivial⟩

theorem a89722 : GoodAt (mkPar 12 5) tab12 [7, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2243.g89722 ⟨a89721, trivial, trivial⟩

theorem a89723 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 319 Block2243.g89723 ⟨trivial, a89722, a89717, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89724 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 46 Block2243.g89724 ⟨a89723, a89716, a89711, a89698, trivial, a89693, trivial, trivial, trivial, a89692, trivial⟩

theorem a89725 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2243.g89725 ⟨a89724, a89687, a89661, a89625, trivial, trivial, trivial, trivial, a89619, trivial⟩

theorem a89726 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2243.g89726 ⟨a89725, a89579, a89465, a89359, trivial, trivial, a89340, trivial⟩

theorem a89727 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2243.g89727 ⟨a89726, a89209, a88863, a88662, trivial⟩

theorem a89728 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2243.g89728 ⟨trivial, trivial, trivial, trivial⟩

theorem a89729 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 27 Block2243.g89729 ⟨trivial, trivial, a89728, trivial, trivial, trivial⟩

theorem a89730 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2243.g89730 ⟨a89729, trivial, trivial⟩

theorem a89731 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2243.g89731 ⟨a89730, trivial, trivial⟩

theorem a89732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2243.g89732 ⟨trivial, trivial, trivial⟩

theorem a89733 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2243.g89733 ⟨trivial, a89732, trivial⟩

theorem a89734 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2243.g89734 ⟨trivial, a89733, trivial⟩

theorem a89735 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2243.g89735 ⟨trivial, trivial, trivial⟩

theorem a89736 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2243.g89736 ⟨trivial, a89735, trivial⟩

theorem a89737 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2243.g89737 ⟨trivial, a89736, trivial, trivial⟩

theorem a89738 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2243.g89738 ⟨trivial, trivial, trivial⟩

theorem a89739 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2243.g89739 ⟨a89738, trivial⟩

theorem a89740 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2243.g89740 ⟨trivial, trivial, trivial, trivial⟩

theorem a89741 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2243.g89741 ⟨trivial, trivial, a89740, trivial, trivial, trivial, trivial, trivial⟩

theorem a89742 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2243.g89742 ⟨a89741, a89739, a89737, trivial, trivial, a89734, trivial⟩

theorem a89743 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2243.g89743 ⟨a89742, a89731, trivial⟩

theorem a89744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2243.g89744 ⟨trivial, trivial, trivial⟩

theorem a89745 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2243.g89745 ⟨trivial, trivial, trivial⟩

theorem a89746 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2243.g89746 ⟨a89745, trivial⟩

theorem a89747 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2243.g89747 ⟨trivial, a89746, trivial⟩

theorem a89748 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2243.g89748 ⟨trivial, a89747, trivial⟩

theorem a89749 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2243.g89749 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89750 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2243.g89750 ⟨a89749, a89748, trivial⟩

theorem a89751 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2243.g89751 ⟨trivial, a89750, trivial⟩

theorem a89752 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2243.g89752 ⟨trivial, a89751, a89744, trivial⟩

theorem a89753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2243.g89753 ⟨trivial, trivial, trivial⟩

theorem a89754 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2243.g89754 ⟨a89753, trivial⟩

theorem a89755 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2243.g89755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2243.g89756 ⟨a89755, trivial, trivial⟩

theorem a89757 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2243.g89757 ⟨a89756, a89754, trivial⟩

theorem a89758 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2243.g89758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89759 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2243.g89759 ⟨a89758, a89757, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
