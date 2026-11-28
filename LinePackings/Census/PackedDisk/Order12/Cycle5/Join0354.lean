module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1416
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1417
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1418
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1419
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0353

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a56640 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1416.g56640 ⟨trivial, trivial, trivial, a56639, trivial⟩

theorem a56641 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1416.g56641 ⟨a56640, a56638, a56626, trivial⟩

theorem a56642 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1416.g56642 ⟨trivial, trivial, trivial⟩

theorem a56643 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1416.g56643 ⟨trivial, trivial, trivial⟩

theorem a56644 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56644 ⟨trivial, a56643, trivial⟩

theorem a56645 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1416.g56645 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56646 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1416.g56646 ⟨a56645, a56644, trivial, a56642, trivial⟩

theorem a56647 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1416.g56647 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56648 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56648 ⟨trivial, a56647, trivial⟩

theorem a56649 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56649 ⟨trivial, a56648, trivial⟩

theorem a56650 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56650 ⟨trivial, a56649, trivial⟩

theorem a56651 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1416.g56651 ⟨trivial, trivial, trivial, trivial, a56650, trivial⟩

theorem a56652 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1416.g56652 ⟨a56651, a56646, trivial⟩

theorem a56653 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1416.g56653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56654 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1416.g56654 ⟨a56653, trivial, trivial, trivial, trivial, trivial⟩

theorem a56655 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1416.g56655 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56656 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56656 ⟨trivial, a56655, trivial⟩

theorem a56657 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1416.g56657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56658 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1416.g56658 ⟨a56657, a56656, trivial, a56654, trivial⟩

theorem a56659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1416.g56659 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1416.g56660 ⟨trivial, trivial, trivial, trivial, a56659, trivial⟩

theorem a56661 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1416.g56661 ⟨a56660, a56658, trivial⟩

theorem a56662 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1416.g56662 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1416.g56663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56664 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56664 ⟨trivial, a56663, trivial⟩

theorem a56665 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1416.g56665 ⟨trivial, a56664, a56662, trivial⟩

theorem a56666 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1416.g56666 ⟨trivial, trivial, trivial, trivial⟩

theorem a56667 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56667 ⟨trivial, a56666, trivial⟩

theorem a56668 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1416.g56668 ⟨trivial, a56667, trivial, trivial, trivial, a56665, trivial⟩

theorem a56669 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1416.g56669 ⟨a56668, trivial, a56661, trivial⟩

theorem a56670 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1416.g56670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56671 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56671 ⟨trivial, a56670, trivial⟩

theorem a56672 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1416.g56672 ⟨trivial, trivial, trivial⟩

theorem a56673 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1416.g56673 ⟨trivial, trivial, trivial⟩

theorem a56674 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1416.g56674 ⟨trivial, a56673, trivial⟩

theorem a56675 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1416.g56675 ⟨trivial, a56674, trivial, a56672, trivial⟩

theorem a56676 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1416.g56676 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56677 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1416.g56677 ⟨trivial, trivial, trivial, a56676, trivial⟩

theorem a56678 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1416.g56678 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56679 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1416.g56679 ⟨a56678, a56677, trivial⟩

theorem a56680 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1417.g56680 ⟨trivial, trivial, trivial, trivial⟩

theorem a56681 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1417.g56681 ⟨trivial, trivial, trivial, trivial, a56680, trivial⟩

theorem a56682 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1417.g56682 ⟨a56681, a56679, trivial⟩

theorem a56683 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1417.g56683 ⟨trivial, a56682, trivial⟩

theorem a56684 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1417.g56684 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56685 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1417.g56685 ⟨trivial, trivial, a56684, trivial⟩

theorem a56686 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1417.g56686 ⟨trivial, trivial, trivial, trivial⟩

theorem a56687 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1417.g56687 ⟨trivial, a56686, trivial⟩

theorem a56688 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1417.g56688 ⟨trivial, a56687, trivial, a56685, trivial⟩

theorem a56689 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1417.g56689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1417.g56690 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56691 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1417.g56691 ⟨trivial, trivial, a56690, trivial⟩

theorem a56692 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1417.g56692 ⟨trivial, trivial, a56691, trivial⟩

theorem a56693 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1417.g56693 ⟨trivial, a56692, trivial⟩

theorem a56694 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1417.g56694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56695 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1417.g56695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a56694, trivial⟩

theorem a56696 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1417.g56696 ⟨a56695, a56693, trivial, a56689, trivial, trivial, trivial, a56688, trivial⟩

theorem a56697 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1417.g56697 ⟨a56696, a56683, a56675, a56671, trivial, trivial, a56669, trivial⟩

theorem a56698 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1417.g56698 ⟨a56697, a56652, trivial, trivial⟩

theorem a56699 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1417.g56699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56700 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1417.g56700 ⟨a56699, trivial, trivial, trivial⟩

theorem a56701 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1417.g56701 ⟨trivial, a56700, trivial⟩

theorem a56702 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1417.g56702 ⟨a56701, a56698, trivial⟩

theorem a56703 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1417.g56703 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56704 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1417.g56704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56705 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1417.g56705 ⟨a56704, a56703, trivial⟩

theorem a56706 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1417.g56706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1417.g56707 ⟨trivial, trivial, trivial, a56706, trivial⟩

theorem a56708 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1417.g56708 ⟨trivial, a56707, trivial⟩

theorem a56709 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1417.g56709 ⟨trivial, trivial, a56708, trivial⟩

theorem a56710 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1417.g56710 ⟨trivial, trivial, trivial⟩

theorem a56711 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1417.g56711 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56712 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1417.g56712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56713 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1417.g56713 ⟨trivial, a56712, trivial⟩

theorem a56714 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1417.g56714 ⟨trivial, trivial, a56713, trivial⟩

theorem a56715 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1417.g56715 ⟨trivial, a56714, trivial⟩

theorem a56716 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1417.g56716 ⟨trivial, trivial, trivial, trivial⟩

theorem a56717 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1417.g56717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a56716, trivial⟩

theorem a56718 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 38 Block1417.g56718 ⟨a56717, a56715, trivial, a56711, a56710, trivial, trivial, a56709, trivial⟩

theorem a56719 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 5 Block1417.g56719 ⟨a56718, trivial, a56705, trivial, trivial⟩

theorem a56720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1418.g56720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56721 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56721 ⟨trivial, a56720, trivial⟩

theorem a56722 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1418.g56722 ⟨trivial, a56721, trivial, trivial⟩

theorem a56723 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56723 ⟨trivial, a56722, trivial⟩

theorem a56724 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1418.g56724 ⟨trivial, trivial, trivial⟩

theorem a56725 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56725 ⟨trivial, a56724, trivial⟩

theorem a56726 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1418.g56726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56727 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1418.g56727 ⟨a56726, a56725, trivial, trivial, trivial⟩

theorem a56728 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56728 ⟨trivial, a56727, trivial⟩

theorem a56729 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1418.g56729 ⟨trivial, a56728, trivial, trivial⟩

theorem a56730 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1418.g56730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56731 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1418.g56731 ⟨trivial, trivial, a56730, trivial⟩

theorem a56732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1418.g56732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56733 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1418.g56733 ⟨trivial, trivial, trivial, a56732, trivial⟩

theorem a56734 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1418.g56734 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56735 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1418.g56735 ⟨a56734, a56733, trivial⟩

theorem a56736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1418.g56736 ⟨trivial, trivial, trivial, trivial⟩

theorem a56737 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1418.g56737 ⟨trivial, trivial, trivial, trivial, a56736, trivial⟩

theorem a56738 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1418.g56738 ⟨a56737, a56735, trivial⟩

theorem a56739 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56739 ⟨trivial, a56738, trivial⟩

theorem a56740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1418.g56740 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56741 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56741 ⟨trivial, a56740, trivial⟩

theorem a56742 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1418.g56742 ⟨trivial, trivial, a56741, trivial⟩

theorem a56743 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1418.g56743 ⟨trivial, trivial, trivial, trivial⟩

theorem a56744 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1418.g56744 ⟨trivial, trivial, a56743, trivial⟩

theorem a56745 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56745 ⟨trivial, a56744, trivial⟩

theorem a56746 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1418.g56746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56747 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1418.g56747 ⟨a56746, a56745, trivial, trivial, trivial, trivial, trivial, a56742, trivial⟩

theorem a56748 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1418.g56748 ⟨a56747, a56739, a56731, trivial, trivial⟩

theorem a56749 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1418.g56749 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56750 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56750 ⟨trivial, a56749, trivial⟩

theorem a56751 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1418.g56751 ⟨a56750, a56748, trivial⟩

theorem a56752 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1418.g56752 ⟨trivial, trivial, trivial, trivial⟩

theorem a56753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1418.g56753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56754 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56754 ⟨trivial, a56753, trivial⟩

theorem a56755 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1418.g56755 ⟨trivial, trivial, a56754, trivial⟩

theorem a56756 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1418.g56756 ⟨trivial, a56755, trivial⟩

theorem a56757 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1418.g56757 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56758 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 5 Block1418.g56758 ⟨a56757, a56756, trivial, a56752, trivial, trivial⟩

theorem a56759 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1418.g56759 ⟨trivial, trivial, trivial, trivial⟩

theorem a56760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1419.g56760 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56761 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1419.g56761 ⟨trivial, a56760, trivial⟩

theorem a56762 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1419.g56762 ⟨trivial, trivial, a56761, trivial⟩

theorem a56763 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1419.g56763 ⟨trivial, a56762, trivial⟩

theorem a56764 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1419.g56764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56765 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1419.g56765 ⟨a56764, a56763, trivial, trivial, trivial, trivial⟩

theorem a56766 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1419.g56766 ⟨trivial, a56765, trivial⟩

theorem a56767 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1419.g56767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56768 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 94 Block1419.g56768 ⟨a56767, a56766, trivial, a56759, trivial, trivial, trivial, trivial, a56758, trivial⟩

theorem a56769 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 38 Block1419.g56769 ⟨a56768, a56751, trivial, a56729, a56723, trivial, trivial, a56719, trivial⟩

theorem a56770 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1419.g56770 ⟨a56769, a56702, a56641, trivial, trivial⟩

theorem a56771 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1419.g56771 ⟨trivial, trivial, trivial, trivial⟩

theorem a56772 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1419.g56772 ⟨a56771, trivial, trivial⟩

theorem a56773 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1419.g56773 ⟨trivial, trivial, trivial⟩

theorem a56774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1419.g56774 ⟨trivial, trivial, trivial⟩

theorem a56775 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1419.g56775 ⟨trivial, a56774, trivial⟩

theorem a56776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1419.g56776 ⟨trivial, a56775, a56773, trivial⟩

theorem a56777 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1419.g56777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56778 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1419.g56778 ⟨a56777, a56776, trivial⟩

theorem a56779 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1419.g56779 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56780 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1419.g56780 ⟨trivial, trivial, trivial, a56779, trivial⟩

theorem a56781 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1419.g56781 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56782 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1419.g56782 ⟨a56781, a56780, trivial⟩

theorem a56783 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1419.g56783 ⟨trivial, trivial, trivial, trivial⟩

theorem a56784 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1419.g56784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a56783, trivial⟩

theorem a56785 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1419.g56785 ⟨a56784, trivial, a56782, trivial⟩

theorem a56786 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1419.g56786 ⟨trivial, trivial, trivial, trivial⟩

theorem a56787 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1419.g56787 ⟨trivial, a56786, trivial⟩

theorem a56788 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1419.g56788 ⟨trivial, trivial, trivial⟩

theorem a56789 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1419.g56789 ⟨trivial, a56788, trivial⟩

theorem a56790 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1419.g56790 ⟨trivial, a56789, trivial, trivial⟩

theorem a56791 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1419.g56791 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56792 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1419.g56792 ⟨trivial, a56791, trivial⟩

theorem a56793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1419.g56793 ⟨trivial, trivial, trivial, trivial⟩

theorem a56794 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1419.g56794 ⟨trivial, trivial, trivial, trivial, trivial, a56793, trivial⟩

theorem a56795 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1419.g56795 ⟨a56794, trivial, a56792, trivial⟩

theorem a56796 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1419.g56796 ⟨trivial, a56795, trivial⟩

theorem a56797 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1419.g56797 ⟨trivial, trivial, trivial, trivial⟩

theorem a56798 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1419.g56798 ⟨trivial, trivial, trivial, a56797, trivial⟩

theorem a56799 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1419.g56799 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
