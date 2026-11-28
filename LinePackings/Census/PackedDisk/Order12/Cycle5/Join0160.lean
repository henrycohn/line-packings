module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0640
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0641
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0642
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0643
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0159

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a25600 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0640.g25600 ⟨a25599, trivial, a25598, trivial⟩

theorem a25601 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0640.g25601 ⟨trivial, trivial, trivial, trivial⟩

theorem a25602 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0640.g25602 ⟨trivial, trivial, a25601, trivial⟩

theorem a25603 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0640.g25603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25604 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0640.g25604 ⟨trivial, trivial, trivial, trivial⟩

theorem a25605 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0640.g25605 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25606 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0640.g25606 ⟨trivial, trivial, a25605, trivial⟩

theorem a25607 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0640.g25607 ⟨a25606, trivial⟩

theorem a25608 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0640.g25608 ⟨trivial, a25607, trivial, a25604, trivial⟩

theorem a25609 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0640.g25609 ⟨trivial, trivial, trivial, a25608, trivial⟩

theorem a25610 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0640.g25610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25611 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25611 ⟨trivial, a25610, trivial⟩

theorem a25612 : GoodAt (mkPar 12 5) tab12 [2, 5, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25612 ⟨trivial, a25611, trivial⟩

theorem a25613 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0640.g25613 ⟨trivial, a25612, trivial, trivial, trivial⟩

theorem a25614 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0640.g25614 ⟨trivial, trivial, trivial, trivial⟩

theorem a25615 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25615 ⟨trivial, a25614, trivial⟩

theorem a25616 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25616 ⟨trivial, a25615, trivial⟩

theorem a25617 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0640.g25617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25618 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0640.g25618 ⟨a25617, a25616, a25613, a25609, a25603, trivial, trivial, a25602, trivial⟩

theorem a25619 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0640.g25619 ⟨a25618, a25600, trivial, trivial, a25588, trivial⟩

theorem a25620 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0640.g25620 ⟨a25619, trivial, trivial⟩

theorem a25621 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0640.g25621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25622 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0640.g25622 ⟨a25621, trivial, trivial⟩

theorem a25623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25623 ⟨trivial, a25622, trivial⟩

theorem a25624 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0640.g25624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25625 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0640.g25625 ⟨a25624, a25623, trivial, trivial⟩

theorem a25626 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25626 ⟨trivial, a25625, trivial⟩

theorem a25627 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25627 ⟨trivial, a25626, trivial⟩

theorem a25628 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0640.g25628 ⟨trivial, trivial, trivial, trivial⟩

theorem a25629 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0640.g25629 ⟨trivial, trivial, a25628, trivial⟩

theorem a25630 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25630 ⟨trivial, a25629, trivial⟩

theorem a25631 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0640.g25631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25632 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0640.g25632 ⟨a25631, a25630, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0640.g25633 ⟨a25632, a25627, trivial, trivial⟩

theorem a25634 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0640.g25634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25635 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0640.g25635 ⟨a25634, trivial, trivial⟩

theorem a25636 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0640.g25636 ⟨trivial, a25635, trivial⟩

theorem a25637 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0640.g25637 ⟨trivial, a25636, trivial, trivial, trivial⟩

theorem a25638 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0640.g25638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25639 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0640.g25639 ⟨a25638, trivial, trivial⟩

theorem a25640 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25640 ⟨trivial, a25639, trivial⟩

theorem a25641 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0641.g25641 ⟨trivial, trivial, trivial, trivial⟩

theorem a25642 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25642 ⟨trivial, a25641, trivial⟩

theorem a25643 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0641.g25643 ⟨trivial, a25642, trivial, trivial, trivial⟩

theorem a25644 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0641.g25644 ⟨trivial, trivial, trivial⟩

theorem a25645 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0641.g25645 ⟨trivial, a25644, trivial, trivial, trivial⟩

theorem a25646 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0641.g25646 ⟨trivial, trivial, trivial, a25645, trivial⟩

theorem a25647 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0641.g25647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25648 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0641.g25648 ⟨trivial, trivial, trivial, trivial⟩

theorem a25649 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25649 ⟨trivial, a25648, trivial⟩

theorem a25650 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0641.g25650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25651 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0641.g25651 ⟨a25650, a25649, trivial, a25647, a25646, trivial, trivial, trivial, a25643, trivial⟩

theorem a25652 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0641.g25652 ⟨a25651, a25640, a25637, trivial, trivial, a25633, trivial⟩

theorem a25653 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0641.g25653 ⟨a25652, a25620, trivial⟩

theorem a25654 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0641.g25654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25655 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0641.g25655 ⟨a25654, trivial, trivial⟩

theorem a25656 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25656 ⟨trivial, a25655, trivial⟩

theorem a25657 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25657 ⟨trivial, a25656, trivial⟩

theorem a25658 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0641.g25658 ⟨a25657, a25653, trivial⟩

theorem a25659 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0641.g25659 ⟨trivial, trivial, trivial, trivial⟩

theorem a25660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25660 ⟨trivial, a25659, trivial⟩

theorem a25661 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0641.g25661 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25662 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0641.g25662 ⟨trivial, trivial, trivial, trivial⟩

theorem a25663 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25663 ⟨trivial, a25662, trivial⟩

theorem a25664 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25664 ⟨trivial, a25663, trivial⟩

theorem a25665 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0641.g25665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25666 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0641.g25666 ⟨a25665, a25664, a25661, trivial, trivial, a25660, trivial⟩

theorem a25667 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0641.g25667 ⟨a25666, trivial, trivial⟩

theorem a25668 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0641.g25668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0641.g25669 ⟨a25668, trivial, trivial⟩

theorem a25670 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25670 ⟨trivial, a25669, trivial⟩

theorem a25671 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0641.g25671 ⟨trivial, trivial, trivial, trivial⟩

theorem a25672 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0641.g25672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a25671, trivial⟩

theorem a25673 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0641.g25673 ⟨a25672, a25670, a25667, trivial⟩

theorem a25674 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0641.g25674 ⟨trivial, trivial, trivial⟩

theorem a25675 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0641.g25675 ⟨trivial, trivial, trivial, trivial⟩

theorem a25676 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25676 ⟨trivial, a25675, trivial⟩

theorem a25677 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0641.g25677 ⟨trivial, trivial, trivial⟩

theorem a25678 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0641.g25678 ⟨trivial, a25677, trivial⟩

theorem a25679 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0641.g25679 ⟨trivial, a25678, trivial, trivial⟩

theorem a25680 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25680 ⟨trivial, a25679, trivial⟩

theorem a25681 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25681 ⟨trivial, a25680, trivial⟩

theorem a25682 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0642.g25682 ⟨trivial, a25681, trivial, a25676, trivial⟩

theorem a25683 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0642.g25683 ⟨trivial, trivial, trivial, trivial⟩

theorem a25684 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25684 ⟨trivial, a25683, trivial⟩

theorem a25685 : GoodAt (mkPar 12 5) tab12 [3, 3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25685 ⟨trivial, a25684, trivial⟩

theorem a25686 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 20 Block0642.g25686 ⟨trivial, a25685, trivial, a25682, a25674, trivial⟩

theorem a25687 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0642.g25687 ⟨trivial, trivial, trivial, trivial⟩

theorem a25688 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0642.g25688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25689 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0642.g25689 ⟨a25688, trivial, trivial⟩

theorem a25690 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0642.g25690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0642.g25691 ⟨a25690, trivial, trivial⟩

theorem a25692 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25692 ⟨trivial, a25691, trivial⟩

theorem a25693 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0642.g25693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25694 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0642.g25694 ⟨a25693, a25692, a25689, trivial⟩

theorem a25695 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25695 ⟨trivial, a25694, trivial⟩

theorem a25696 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0642.g25696 ⟨trivial, a25695, trivial, a25687, trivial⟩

theorem a25697 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0642.g25697 ⟨trivial, trivial, trivial, trivial⟩

theorem a25698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25698 ⟨trivial, a25697, trivial⟩

theorem a25699 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0642.g25699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25700 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0642.g25700 ⟨trivial, trivial, trivial, trivial⟩

theorem a25701 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25701 ⟨trivial, a25700, trivial⟩

theorem a25702 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25702 ⟨trivial, a25701, trivial⟩

theorem a25703 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0642.g25703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25704 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0642.g25704 ⟨a25703, a25702, a25699, trivial, trivial, a25698, trivial⟩

theorem a25705 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0642.g25705 ⟨a25704, trivial, trivial⟩

theorem a25706 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0642.g25706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25707 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0642.g25707 ⟨a25706, trivial, trivial⟩

theorem a25708 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25708 ⟨trivial, a25707, trivial⟩

theorem a25709 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0642.g25709 ⟨trivial, trivial, trivial, trivial⟩

theorem a25710 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0642.g25710 ⟨trivial, trivial, trivial, trivial⟩

theorem a25711 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25711 ⟨trivial, a25710, trivial⟩

theorem a25712 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0642.g25712 ⟨trivial, a25711, trivial, trivial, trivial, trivial, a25709, trivial⟩

theorem a25713 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0642.g25713 ⟨a25712, a25708, a25705, trivial⟩

theorem a25714 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25714 ⟨trivial, a25713, trivial⟩

theorem a25715 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0642.g25715 ⟨trivial, trivial, trivial, trivial⟩

theorem a25716 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25716 ⟨trivial, a25715, trivial⟩

theorem a25717 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0642.g25717 ⟨trivial, a25716, trivial⟩

theorem a25718 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0642.g25718 ⟨trivial, a25717, trivial, trivial⟩

theorem a25719 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0642.g25719 ⟨trivial, trivial, trivial, trivial⟩

theorem a25720 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25720 ⟨trivial, a25719, trivial⟩

theorem a25721 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0643.g25721 ⟨trivial, a25720, trivial, a25718, trivial⟩

theorem a25722 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 5, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0643.g25722 ⟨trivial, trivial, trivial, trivial⟩

theorem a25723 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25723 ⟨trivial, a25722, trivial⟩

theorem a25724 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0643.g25724 ⟨trivial, a25723, trivial, trivial, trivial⟩

theorem a25725 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0643.g25725 ⟨trivial, trivial, trivial, a25724, trivial, trivial⟩

theorem a25726 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0643.g25726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25727 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25727 ⟨trivial, a25726, trivial⟩

theorem a25728 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0643.g25728 ⟨trivial, a25727, trivial, trivial, trivial⟩

theorem a25729 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0643.g25729 ⟨trivial, trivial, trivial, trivial⟩

theorem a25730 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25730 ⟨trivial, a25729, trivial⟩

theorem a25731 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25731 ⟨trivial, a25730, trivial⟩

theorem a25732 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0643.g25732 ⟨trivial, a25731, trivial, trivial⟩

theorem a25733 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0643.g25733 ⟨trivial, trivial, trivial⟩

theorem a25734 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25734 ⟨trivial, a25733, trivial⟩

theorem a25735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0643.g25735 ⟨trivial, a25734, trivial, trivial⟩

theorem a25736 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25736 ⟨trivial, a25735, trivial⟩

theorem a25737 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0643.g25737 ⟨trivial, a25736, trivial, a25732, trivial⟩

theorem a25738 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25738 ⟨trivial, a25737, trivial⟩

theorem a25739 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0643.g25739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25740 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 158 Block0643.g25740 ⟨a25739, a25738, trivial, a25728, a25725, trivial, trivial, trivial, trivial, a25721, trivial⟩

theorem a25741 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0643.g25741 ⟨a25740, a25714, trivial, a25696, a25686, trivial, trivial, a25673, trivial⟩

theorem a25742 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0643.g25742 ⟨a25741, a25658, a25581, a25552, trivial⟩

theorem a25743 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0643.g25743 ⟨trivial, trivial, trivial⟩

theorem a25744 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25744 ⟨trivial, a25743, trivial⟩

theorem a25745 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0643.g25745 ⟨trivial, a25744, trivial, trivial, trivial, trivial⟩

theorem a25746 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0643.g25746 ⟨a25745, trivial, trivial⟩

theorem a25747 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0643.g25747 ⟨trivial, trivial, trivial⟩

theorem a25748 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25748 ⟨trivial, a25747, trivial⟩

theorem a25749 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0643.g25749 ⟨trivial, a25748, trivial, trivial, trivial, trivial⟩

theorem a25750 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0643.g25750 ⟨a25749, trivial, trivial⟩

theorem a25751 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0643.g25751 ⟨trivial, trivial, a25750, trivial⟩

theorem a25752 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0643.g25752 ⟨trivial, trivial, trivial⟩

theorem a25753 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25753 ⟨trivial, a25752, trivial⟩

theorem a25754 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0643.g25754 ⟨trivial, a25753, trivial, trivial, trivial, trivial⟩

theorem a25755 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0643.g25755 ⟨a25754, trivial, trivial⟩

theorem a25756 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25756 ⟨trivial, a25755, trivial⟩

theorem a25757 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0643.g25757 ⟨trivial, a25756, a25751, a25746, trivial⟩

theorem a25758 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0643.g25758 ⟨trivial, trivial, trivial⟩

theorem a25759 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0643.g25759 ⟨trivial, a25758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
