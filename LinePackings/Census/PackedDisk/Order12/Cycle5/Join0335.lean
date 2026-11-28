module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1340
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1341
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1342
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1343
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0333
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0334

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a53600 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 30 Block1340.g53600 ⟨a53599, a53595, a53592, a53585, trivial, trivial, trivial, trivial, a53584, trivial⟩

theorem a53601 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1340.g53601 ⟨a53600, a53583, a53569, a53548, trivial, trivial, trivial, a53547, trivial⟩

theorem a53602 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1340.g53602 ⟨a53601, a53531, a53492, trivial, trivial, a53461, trivial⟩

theorem a53603 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1340.g53603 ⟨a53602, a53423, a53330, trivial⟩

theorem a53604 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1340.g53604 ⟨trivial, trivial, trivial⟩

theorem a53605 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1340.g53605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53606 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1340.g53606 ⟨a53605, trivial, trivial, trivial, trivial, trivial⟩

theorem a53607 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1340.g53607 ⟨a53606, a53604, trivial⟩

theorem a53608 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1340.g53608 ⟨trivial, trivial, trivial⟩

theorem a53609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1340.g53609 ⟨trivial, a53608, trivial⟩

theorem a53610 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1340.g53610 ⟨a53609, trivial⟩

theorem a53611 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1340.g53611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53612 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1340.g53612 ⟨a53611, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53613 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1340.g53613 ⟨a53612, a53610, a53607, trivial⟩

theorem a53614 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1340.g53614 ⟨trivial, a53613, trivial⟩

theorem a53615 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1340.g53615 ⟨a53614, a53603, trivial⟩

theorem a53616 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1340.g53616 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53617 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1340.g53617 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53618 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 51 Block1340.g53618 ⟨trivial, trivial, a53617, a53616, trivial, trivial, trivial⟩

theorem a53619 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1340.g53619 ⟨a53618, trivial, trivial⟩

theorem a53620 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1340.g53620 ⟨a53619, trivial, trivial⟩

theorem a53621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1340.g53621 ⟨trivial, trivial, trivial, trivial⟩

theorem a53622 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1340.g53622 ⟨trivial, a53621, trivial⟩

theorem a53623 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1340.g53623 ⟨trivial, a53622, trivial, trivial⟩

theorem a53624 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1340.g53624 ⟨trivial, a53623, trivial⟩

theorem a53625 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1340.g53625 ⟨trivial, a53624, trivial⟩

theorem a53626 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1340.g53626 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53627 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1340.g53627 ⟨a53626, a53625, trivial⟩

theorem a53628 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1340.g53628 ⟨trivial, trivial, trivial⟩

theorem a53629 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1340.g53629 ⟨trivial, a53628, trivial⟩

theorem a53630 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1340.g53630 ⟨trivial, a53629, trivial, trivial, trivial⟩

theorem a53631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1340.g53631 ⟨trivial, trivial, trivial⟩

theorem a53632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1340.g53632 ⟨trivial, a53631, trivial, trivial⟩

theorem a53633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1340.g53633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1340.g53634 ⟨a53633, a53632, trivial⟩

theorem a53635 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1340.g53635 ⟨trivial, a53634, trivial⟩

theorem a53636 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1340.g53636 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53637 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1340.g53637 ⟨a53636, a53635, trivial⟩

theorem a53638 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1340.g53638 ⟨trivial, a53637, trivial⟩

theorem a53639 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1340.g53639 ⟨trivial, trivial, trivial, trivial⟩

theorem a53640 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1341.g53640 ⟨trivial, trivial, trivial, trivial⟩

theorem a53641 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1341.g53641 ⟨a53640, trivial⟩

theorem a53642 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1341.g53642 ⟨trivial, a53641, trivial, trivial, trivial⟩

theorem a53643 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1341.g53643 ⟨trivial, trivial, trivial, a53642, trivial, trivial⟩

theorem a53644 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1341.g53644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53645 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1341.g53645 ⟨trivial, trivial, trivial⟩

theorem a53646 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1341.g53646 ⟨trivial, a53645, trivial⟩

theorem a53647 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1341.g53647 ⟨trivial, a53646, trivial⟩

theorem a53648 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1341.g53648 ⟨trivial, a53647, trivial, trivial⟩

theorem a53649 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1341.g53649 ⟨trivial, a53648, trivial⟩

theorem a53650 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1341.g53650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53651 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block1341.g53651 ⟨a53650, a53649, trivial, a53644, a53643, trivial, trivial, a53639, trivial⟩

theorem a53652 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1341.g53652 ⟨a53651, a53638, a53630, trivial, trivial, a53627, trivial⟩

theorem a53653 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1341.g53653 ⟨a53652, a53620, trivial⟩

theorem a53654 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1341.g53654 ⟨trivial, trivial, trivial⟩

theorem a53655 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1341.g53655 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53656 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1341.g53656 ⟨a53655, a53654, trivial⟩

theorem a53657 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1341.g53657 ⟨trivial, trivial, trivial⟩

theorem a53658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1341.g53658 ⟨a53657, trivial⟩

theorem a53659 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1341.g53659 ⟨trivial, a53658, trivial⟩

theorem a53660 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1341.g53660 ⟨trivial, a53659, trivial, trivial⟩

theorem a53661 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1341.g53661 ⟨a53660, trivial⟩

theorem a53662 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1341.g53662 ⟨trivial, a53661, trivial⟩

theorem a53663 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1341.g53663 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53664 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1341.g53664 ⟨a53663, a53662, trivial⟩

theorem a53665 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1341.g53665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53666 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1341.g53666 ⟨a53665, trivial, trivial, trivial, trivial, trivial⟩

theorem a53667 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1341.g53667 ⟨a53666, a53664, trivial⟩

theorem a53668 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1341.g53668 ⟨trivial, a53667, trivial⟩

theorem a53669 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1341.g53669 ⟨trivial, a53668, trivial, a53656, trivial⟩

theorem a53670 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1341.g53670 ⟨trivial, trivial, trivial⟩

theorem a53671 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1341.g53671 ⟨a53670, trivial⟩

theorem a53672 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1341.g53672 ⟨trivial, a53671, trivial⟩

theorem a53673 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1341.g53673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53674 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1341.g53674 ⟨a53673, a53672, trivial, trivial⟩

theorem a53675 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1341.g53675 ⟨a53674, trivial⟩

theorem a53676 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1341.g53676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53677 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1341.g53677 ⟨a53676, trivial, trivial⟩

theorem a53678 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1341.g53678 ⟨a53677, a53675, trivial⟩

theorem a53679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1341.g53679 ⟨trivial, trivial, trivial, trivial⟩

theorem a53680 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1342.g53680 ⟨a53679, trivial⟩

theorem a53681 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1342.g53681 ⟨trivial, a53680, trivial, trivial, trivial⟩

theorem a53682 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1342.g53682 ⟨trivial, trivial, trivial, a53681, trivial⟩

theorem a53683 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 119 Block1342.g53683 ⟨trivial, trivial, trivial, a53682, trivial, trivial, trivial, trivial⟩

theorem a53684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1342.g53684 ⟨a53683, trivial, trivial, trivial, trivial⟩

theorem a53685 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1342.g53685 ⟨a53684, a53678, trivial⟩

theorem a53686 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1342.g53686 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53687 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1342.g53687 ⟨a53686, trivial, trivial⟩

theorem a53688 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1342.g53688 ⟨trivial, a53687, trivial⟩

theorem a53689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1342.g53689 ⟨trivial, trivial, a53688, trivial⟩

theorem a53690 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1342.g53690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53691 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1342.g53691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53692 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1342.g53692 ⟨a53691, trivial, trivial⟩

theorem a53693 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1342.g53693 ⟨trivial, a53692, trivial⟩

theorem a53694 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1342.g53694 ⟨trivial, a53693, trivial⟩

theorem a53695 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1342.g53695 ⟨trivial, a53694, trivial⟩

theorem a53696 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1342.g53696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53697 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1342.g53697 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53698 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1342.g53698 ⟨trivial, trivial, trivial, a53697, trivial⟩

theorem a53699 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 494 Block1342.g53699 ⟨trivial, trivial, trivial, trivial, a53698, trivial, trivial, trivial, a53696, trivial⟩

theorem a53700 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1342.g53700 ⟨a53699, a53695, a53690, trivial, trivial, a53689, trivial⟩

theorem a53701 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1342.g53701 ⟨a53700, a53685, trivial⟩

theorem a53702 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1342.g53702 ⟨trivial, trivial, trivial⟩

theorem a53703 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1342.g53703 ⟨trivial, a53702, trivial⟩

theorem a53704 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1342.g53704 ⟨a53703, a53701, trivial⟩

theorem a53705 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1342.g53705 ⟨trivial, trivial, trivial⟩

theorem a53706 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1342.g53706 ⟨trivial, trivial, trivial⟩

theorem a53707 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1342.g53707 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1342.g53708 ⟨a53707, a53706, trivial⟩

theorem a53709 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1342.g53709 ⟨trivial, a53708, trivial⟩

theorem a53710 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1342.g53710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53711 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1342.g53711 ⟨a53710, a53709, a53705, trivial⟩

theorem a53712 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1342.g53712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53713 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1342.g53713 ⟨trivial, trivial, trivial, a53712, trivial, trivial⟩

theorem a53714 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1342.g53714 ⟨trivial, trivial, trivial, trivial⟩

theorem a53715 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1342.g53715 ⟨trivial, trivial, trivial, trivial⟩

theorem a53716 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1342.g53716 ⟨trivial, a53715, trivial⟩

theorem a53717 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1342.g53717 ⟨trivial, a53716, trivial, a53714, trivial⟩

theorem a53718 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1342.g53718 ⟨trivial, trivial, trivial⟩

theorem a53719 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1342.g53719 ⟨trivial, a53718, trivial⟩

theorem a53720 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1343.g53720 ⟨trivial, trivial, trivial⟩

theorem a53721 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1343.g53721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53722 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1343.g53722 ⟨a53721, a53720, trivial⟩

theorem a53723 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1343.g53723 ⟨trivial, a53722, trivial⟩

theorem a53724 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1343.g53724 ⟨trivial, trivial, trivial, trivial⟩

theorem a53725 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1343.g53725 ⟨trivial, a53724, trivial⟩

theorem a53726 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1343.g53726 ⟨trivial, a53725, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53727 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1343.g53727 ⟨a53726, a53723, a53719, trivial⟩

theorem a53728 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1343.g53728 ⟨trivial, a53727, trivial⟩

theorem a53729 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1343.g53729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53730 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1343.g53730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53731 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1343.g53731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53732 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1343.g53732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53733 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1343.g53733 ⟨trivial, a53732, trivial⟩

theorem a53734 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1343.g53734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53735 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 158 Block1343.g53735 ⟨a53734, a53733, trivial, a53731, a53730, trivial, trivial, trivial, trivial, a53729, trivial⟩

theorem a53736 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block1343.g53736 ⟨a53735, a53728, trivial, a53717, a53713, trivial, trivial, a53711, trivial⟩

theorem a53737 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1343.g53737 ⟨a53736, a53704, a53669, a53653, trivial⟩

theorem a53738 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1343.g53738 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53739 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1343.g53739 ⟨a53738, trivial, trivial⟩

theorem a53740 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1343.g53740 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53741 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1343.g53741 ⟨a53740, trivial, trivial⟩

theorem a53742 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1343.g53742 ⟨trivial, trivial, a53741, trivial⟩

theorem a53743 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1343.g53743 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53744 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1343.g53744 ⟨a53743, trivial, trivial⟩

theorem a53745 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1343.g53745 ⟨trivial, a53744, trivial⟩

theorem a53746 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1343.g53746 ⟨trivial, a53745, a53742, a53739, trivial⟩

theorem a53747 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1343.g53747 ⟨trivial, trivial, trivial, trivial⟩

theorem a53748 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1343.g53748 ⟨a53747, trivial, trivial⟩

theorem a53749 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1343.g53749 ⟨trivial, trivial, trivial, trivial⟩

theorem a53750 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1343.g53750 ⟨trivial, a53749, trivial⟩

theorem a53751 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1343.g53751 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53752 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1343.g53752 ⟨a53751, a53750, trivial, trivial, trivial, trivial⟩

theorem a53753 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1343.g53753 ⟨a53752, a53748, trivial⟩

theorem a53754 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1343.g53754 ⟨trivial, trivial, trivial⟩

theorem a53755 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1343.g53755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1343.g53756 ⟨a53755, a53754, trivial⟩

theorem a53757 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1343.g53757 ⟨trivial, a53756, trivial⟩

theorem a53758 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1343.g53758 ⟨trivial, trivial, trivial, trivial⟩

theorem a53759 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1343.g53759 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
