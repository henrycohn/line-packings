module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0640
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0641
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0642
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0643
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0159

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a25600 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0640.g25600 ⟨trivial, trivial, trivial⟩

theorem a25601 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25601 ⟨trivial, a25600, trivial⟩

theorem a25602 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0640.g25602 ⟨trivial, a25601, trivial, trivial, trivial, trivial⟩

theorem a25603 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25603 ⟨trivial, a25602, trivial⟩

theorem a25604 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0640.g25604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25605 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0640.g25605 ⟨a25604, a25603, trivial, trivial, trivial, trivial, trivial, a25599, trivial⟩

theorem a25606 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 10 Block0640.g25606 ⟨a25605, a25595, trivial, a25589, trivial, a25588, trivial⟩

theorem a25607 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0640.g25607 ⟨a25606, a25580, a25570, trivial⟩

theorem a25608 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0640.g25608 ⟨trivial, trivial, trivial, trivial⟩

theorem a25609 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25609 ⟨trivial, a25608, trivial⟩

theorem a25610 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0640.g25610 ⟨a25609, a25607, trivial⟩

theorem a25611 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0640.g25611 ⟨trivial, trivial, trivial, trivial⟩

theorem a25612 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25612 ⟨trivial, a25611, trivial⟩

theorem a25613 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0640.g25613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25614 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0640.g25614 ⟨a25613, a25612, trivial, trivial⟩

theorem a25615 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0640.g25615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25616 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0640.g25616 ⟨a25615, trivial, trivial, trivial⟩

theorem a25617 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25617 ⟨trivial, a25616, trivial⟩

theorem a25618 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0640.g25618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25619 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0640.g25619 ⟨a25618, a25617, a25614, trivial⟩

theorem a25620 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0640.g25620 ⟨trivial, trivial, trivial, trivial⟩

theorem a25621 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0640.g25621 ⟨trivial, trivial, trivial, trivial⟩

theorem a25622 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25622 ⟨trivial, a25621, trivial⟩

theorem a25623 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0640.g25623 ⟨trivial, a25622, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25624 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0640.g25624 ⟨a25623, trivial, a25620, trivial, trivial⟩

theorem a25625 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0640.g25625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25626 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0640.g25626 ⟨a25625, trivial, trivial, trivial, trivial⟩

theorem a25627 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25627 ⟨trivial, a25626, trivial⟩

theorem a25628 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0640.g25628 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25629 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0640.g25629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25630 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25630 ⟨trivial, a25629, trivial⟩

theorem a25631 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0640.g25631 ⟨trivial, a25630, trivial, trivial, trivial, trivial, a25628, trivial⟩

theorem a25632 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0640.g25632 ⟨a25631, a25627, trivial, a25624, trivial⟩

theorem a25633 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25633 ⟨trivial, a25632, trivial⟩

theorem a25634 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0640.g25634 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25635 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0640.g25635 ⟨trivial, trivial, trivial⟩

theorem a25636 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0640.g25636 ⟨trivial, a25635, trivial, a25634, trivial⟩

theorem a25637 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0640.g25637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25638 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0640.g25638 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25639 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0640.g25639 ⟨trivial, a25638, trivial⟩

theorem a25640 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0641.g25640 ⟨trivial, a25639, trivial, trivial, a25637, trivial⟩

theorem a25641 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25641 ⟨trivial, a25640, trivial⟩

theorem a25642 : GoodAt (mkPar 11 4) tab11 [6, 6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0641.g25642 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25643 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0641.g25643 ⟨a25642, a25641, trivial, trivial, trivial, trivial, a25636, trivial⟩

theorem a25644 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0641.g25644 ⟨a25643, a25633, trivial, trivial, trivial, trivial, a25619, trivial⟩

theorem a25645 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0641.g25645 ⟨a25644, a25610, a25550, a25549, trivial, a25547, trivial⟩

theorem a25646 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0641.g25646 ⟨a25645, a25507, trivial, trivial⟩

theorem a25647 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0641.g25647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25648 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0641.g25648 ⟨a25647, trivial, trivial, trivial, trivial, trivial⟩

theorem a25649 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0641.g25649 ⟨a25648, trivial, trivial, trivial⟩

theorem a25650 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0641.g25650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25651 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0641.g25651 ⟨a25650, trivial, trivial, trivial, trivial⟩

theorem a25652 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0641.g25652 ⟨a25651, a25649, trivial⟩

theorem a25653 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25653 ⟨trivial, a25652, trivial⟩

theorem a25654 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0641.g25654 ⟨trivial, trivial, trivial⟩

theorem a25655 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0641.g25655 ⟨trivial, trivial, trivial, trivial⟩

theorem a25656 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25656 ⟨trivial, a25655, trivial⟩

theorem a25657 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0641.g25657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25658 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0641.g25658 ⟨a25657, a25656, trivial, trivial, trivial, a25654, trivial⟩

theorem a25659 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0641.g25659 ⟨a25658, a25653, trivial, trivial⟩

theorem a25660 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0641.g25660 ⟨trivial, trivial, trivial⟩

theorem a25661 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0641.g25661 ⟨a25660, a25659, trivial⟩

theorem a25662 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0641.g25662 ⟨a25661, a25646, trivial⟩

theorem a25663 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0641.g25663 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25664 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0641.g25664 ⟨a25663, trivial, trivial⟩

theorem a25665 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0641.g25665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25666 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25666 ⟨trivial, a25665, trivial⟩

theorem a25667 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25667 ⟨trivial, a25666, trivial⟩

theorem a25668 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0641.g25668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25669 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25669 ⟨trivial, a25668, trivial⟩

theorem a25670 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25670 ⟨trivial, a25669, trivial⟩

theorem a25671 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25671 ⟨trivial, a25670, trivial⟩

theorem a25672 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0641.g25672 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25673 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0641.g25673 ⟨a25672, a25671, trivial, trivial, a25667, trivial⟩

theorem a25674 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0641.g25674 ⟨a25673, a25664, trivial⟩

theorem a25675 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0641.g25675 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25676 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0641.g25676 ⟨trivial, trivial, a25675, trivial⟩

theorem a25677 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25677 ⟨trivial, a25676, trivial⟩

theorem a25678 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0641.g25678 ⟨trivial, a25677, trivial⟩

theorem a25679 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0641.g25679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25680 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0642.g25680 ⟨a25679, trivial, trivial, trivial⟩

theorem a25681 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0642.g25681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25682 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0642.g25682 ⟨a25681, trivial, trivial, a25680, trivial⟩

theorem a25683 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25683 ⟨trivial, a25682, trivial⟩

theorem a25684 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25684 ⟨trivial, a25683, trivial⟩

theorem a25685 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0642.g25685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25686 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0642.g25686 ⟨trivial, trivial, a25685, trivial⟩

theorem a25687 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0642.g25687 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25688 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25688 ⟨trivial, a25687, trivial⟩

theorem a25689 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25689 ⟨trivial, a25688, trivial⟩

theorem a25690 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0642.g25690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25691 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0642.g25691 ⟨trivial, trivial, a25690, trivial⟩

theorem a25692 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25692 ⟨trivial, a25691, trivial⟩

theorem a25693 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0642.g25693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25694 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0642.g25694 ⟨a25693, a25692, a25689, trivial, trivial, trivial, a25686, trivial⟩

theorem a25695 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0642.g25695 ⟨a25694, a25684, a25678, trivial, trivial, trivial, trivial⟩

theorem a25696 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0642.g25696 ⟨a25695, a25674, trivial, trivial⟩

theorem a25697 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0642.g25697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25698 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0642.g25698 ⟨a25697, trivial, trivial, trivial⟩

theorem a25699 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0642.g25699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25700 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0642.g25700 ⟨trivial, trivial, trivial⟩

theorem a25701 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25701 ⟨trivial, a25700, trivial⟩

theorem a25702 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0642.g25702 ⟨trivial, a25701, trivial, trivial, trivial, trivial⟩

theorem a25703 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25703 ⟨trivial, a25702, trivial⟩

theorem a25704 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0642.g25704 ⟨trivial, a25703, trivial, trivial, trivial, trivial, trivial, a25699, trivial⟩

theorem a25705 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0642.g25705 ⟨a25704, trivial, trivial, a25698, trivial⟩

theorem a25706 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0642.g25706 ⟨a25705, a25696, trivial⟩

theorem a25707 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0642.g25707 ⟨trivial, trivial, trivial, trivial⟩

theorem a25708 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25708 ⟨trivial, a25707, trivial⟩

theorem a25709 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0642.g25709 ⟨trivial, a25708, trivial⟩

theorem a25710 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0642.g25710 ⟨a25709, a25706, trivial⟩

theorem a25711 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0642.g25711 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25712 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0642.g25712 ⟨a25711, trivial, trivial, trivial, trivial⟩

theorem a25713 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0642.g25713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25714 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0642.g25714 ⟨a25713, a25712, trivial⟩

theorem a25715 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0642.g25715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25716 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0642.g25716 ⟨a25715, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25717 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0642.g25717 ⟨a25716, a25714, trivial, trivial⟩

theorem a25718 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0642.g25718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25719 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0642.g25719 ⟨a25718, a25717, trivial⟩

theorem a25720 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0643.g25720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25721 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0643.g25721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25722 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0643.g25722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25723 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0643.g25723 ⟨a25722, a25721, trivial⟩

theorem a25724 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0643.g25724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25725 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0643.g25725 ⟨trivial, a25724, trivial⟩

theorem a25726 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0643.g25726 ⟨trivial, a25725, trivial⟩

theorem a25727 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0643.g25727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25728 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0643.g25728 ⟨a25727, a25726, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25729 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0643.g25729 ⟨a25728, a25723, trivial, trivial⟩

theorem a25730 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0643.g25730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25731 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0643.g25731 ⟨a25730, trivial, trivial, trivial⟩

theorem a25732 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0643.g25732 ⟨trivial, a25731, trivial⟩

theorem a25733 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0643.g25733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25734 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0643.g25734 ⟨a25733, a25732, a25729, trivial⟩

theorem a25735 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0643.g25735 ⟨trivial, a25734, trivial⟩

theorem a25736 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0643.g25736 ⟨trivial, trivial, trivial, trivial⟩

theorem a25737 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0643.g25737 ⟨trivial, trivial, a25736, trivial⟩

theorem a25738 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 7, 6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0643.g25738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25739 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0643.g25739 ⟨trivial, trivial, a25738, trivial, trivial⟩

theorem a25740 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0643.g25740 ⟨trivial, trivial, trivial⟩

theorem a25741 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0643.g25741 ⟨trivial, a25740, trivial, a25739, trivial⟩

theorem a25742 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0643.g25742 ⟨trivial, a25741, trivial⟩

theorem a25743 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0643.g25743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25744 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 126 Block0643.g25744 ⟨a25743, a25742, trivial, trivial, trivial, trivial, trivial, trivial, a25737, trivial⟩

theorem a25745 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0643.g25745 ⟨a25744, a25735, trivial, a25720, trivial, trivial, a25719, trivial⟩

theorem a25746 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0643.g25746 ⟨a25745, a25710, trivial, trivial⟩

theorem a25747 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0643.g25747 ⟨trivial, trivial, trivial⟩

theorem a25748 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0643.g25748 ⟨trivial, a25747, trivial, trivial⟩

theorem a25749 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0643.g25749 ⟨a25748, trivial⟩

theorem a25750 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0643.g25750 ⟨a25749, trivial⟩

theorem a25751 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0643.g25751 ⟨trivial, trivial, trivial⟩

theorem a25752 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0643.g25752 ⟨trivial, a25751, trivial, trivial⟩

theorem a25753 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0643.g25753 ⟨a25752, trivial⟩

theorem a25754 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0643.g25754 ⟨trivial, a25753, trivial, trivial⟩

theorem a25755 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0643.g25755 ⟨a25754, a25750, trivial⟩

theorem a25756 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0643.g25756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25757 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0643.g25757 ⟨a25756, trivial, trivial, trivial⟩

theorem a25758 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0643.g25758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25759 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0643.g25759 ⟨a25758, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
