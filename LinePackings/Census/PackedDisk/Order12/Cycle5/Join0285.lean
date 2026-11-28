module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1140
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1141
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1142
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1143
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0284

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a45600 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45600 ⟨trivial, a45599, trivial⟩

theorem a45601 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1140.g45601 ⟨trivial, a45600, trivial, trivial, a45596, trivial⟩

theorem a45602 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1140.g45602 ⟨a45601, a45595, trivial⟩

theorem a45603 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45603 ⟨trivial, a45602, trivial⟩

theorem a45604 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1140.g45604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45605 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1140.g45605 ⟨a45604, trivial, trivial, trivial⟩

theorem a45606 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45606 ⟨trivial, a45605, trivial⟩

theorem a45607 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45607 ⟨trivial, a45606, trivial⟩

theorem a45608 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1140.g45608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45609 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1140.g45609 ⟨a45608, a45607, trivial, trivial⟩

theorem a45610 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1140.g45610 ⟨trivial, trivial, trivial, trivial⟩

theorem a45611 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45611 ⟨trivial, a45610, trivial⟩

theorem a45612 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45612 ⟨trivial, a45611, trivial⟩

theorem a45613 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1140.g45613 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45614 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1140.g45614 ⟨a45613, a45612, trivial, trivial⟩

theorem a45615 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45615 ⟨trivial, a45614, trivial⟩

theorem a45616 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1140.g45616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45617 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1140.g45617 ⟨a45616, a45615, trivial, a45609, trivial⟩

theorem a45618 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1140.g45618 ⟨trivial, trivial, trivial, trivial⟩

theorem a45619 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1140.g45619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45620 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1140.g45620 ⟨a45619, a45618, trivial, trivial⟩

theorem a45621 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45621 ⟨trivial, a45620, trivial⟩

theorem a45622 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1140.g45622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45623 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1140.g45623 ⟨a45622, a45621, trivial, trivial, trivial⟩

theorem a45624 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1140.g45624 ⟨trivial, trivial, trivial, trivial⟩

theorem a45625 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45625 ⟨trivial, a45624, trivial⟩

theorem a45626 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45626 ⟨trivial, a45625, trivial⟩

theorem a45627 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1140.g45627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45628 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1140.g45628 ⟨a45627, trivial, trivial, trivial⟩

theorem a45629 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45629 ⟨trivial, a45628, trivial⟩

theorem a45630 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1140.g45630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45631 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1140.g45631 ⟨a45630, a45629, a45626, trivial, trivial⟩

theorem a45632 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1140.g45632 ⟨trivial, a45631, trivial⟩

theorem a45633 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1140.g45633 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45634 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1140.g45634 ⟨trivial, trivial, trivial, trivial, trivial, a45633, trivial⟩

theorem a45635 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1140.g45635 ⟨a45634, a45632, a45623, trivial⟩

theorem a45636 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1140.g45636 ⟨a45635, trivial⟩

theorem a45637 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1140.g45637 ⟨trivial, trivial, trivial, trivial⟩

theorem a45638 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1140.g45638 ⟨a45637, trivial⟩

theorem a45639 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1140.g45639 ⟨a45638, a45636, trivial, trivial⟩

theorem a45640 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1141.g45640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45641 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1141.g45641 ⟨a45640, trivial, trivial, trivial⟩

theorem a45642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1141.g45642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45643 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1141.g45643 ⟨trivial, trivial, trivial⟩

theorem a45644 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block1141.g45644 ⟨trivial, trivial, a45643, trivial, trivial, trivial, a45642, trivial⟩

theorem a45645 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1141.g45645 ⟨a45644, a45641, trivial⟩

theorem a45646 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45646 ⟨trivial, a45645, trivial⟩

theorem a45647 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1141.g45647 ⟨trivial, trivial, trivial, trivial⟩

theorem a45648 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45648 ⟨trivial, a45647, trivial⟩

theorem a45649 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1141.g45649 ⟨trivial, a45648, trivial, trivial, trivial, trivial, trivial⟩

theorem a45650 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1141.g45650 ⟨a45649, a45646, trivial, trivial⟩

theorem a45651 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1141.g45651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45652 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1141.g45652 ⟨a45651, trivial, trivial, trivial⟩

theorem a45653 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1141.g45653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45654 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1141.g45654 ⟨a45653, a45652, trivial⟩

theorem a45655 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45655 ⟨trivial, a45654, trivial⟩

theorem a45656 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1141.g45656 ⟨trivial, trivial, trivial, trivial⟩

theorem a45657 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45657 ⟨trivial, a45656, trivial⟩

theorem a45658 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45658 ⟨trivial, a45657, trivial⟩

theorem a45659 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 27 Block1141.g45659 ⟨trivial, trivial, a45658, trivial, trivial, trivial⟩

theorem a45660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1141.g45660 ⟨a45659, a45655, trivial, trivial⟩

theorem a45661 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45661 ⟨trivial, a45660, trivial⟩

theorem a45662 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1141.g45662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45663 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1141.g45663 ⟨a45662, a45661, a45650, trivial⟩

theorem a45664 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45664 ⟨trivial, a45663, trivial⟩

theorem a45665 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1141.g45665 ⟨trivial, trivial, trivial⟩

theorem a45666 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45666 ⟨trivial, a45665, trivial⟩

theorem a45667 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1141.g45667 ⟨trivial, a45666, trivial, trivial, trivial⟩

theorem a45668 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1141.g45668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45669 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45669 ⟨trivial, a45668, trivial⟩

theorem a45670 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1141.g45670 ⟨trivial, a45669, trivial, trivial, a45667, trivial⟩

theorem a45671 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1141.g45671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45672 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1141.g45672 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45673 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45673 ⟨trivial, a45672, trivial⟩

theorem a45674 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1141.g45674 ⟨trivial, a45673, trivial, trivial⟩

theorem a45675 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1141.g45675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1141.g45676 ⟨a45675, a45674, a45671, trivial⟩

theorem a45677 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1141.g45677 ⟨trivial, a45676, trivial⟩

theorem a45678 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1141.g45678 ⟨trivial, a45677, trivial, trivial, trivial⟩

theorem a45679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1141.g45679 ⟨trivial, trivial, trivial, trivial⟩

theorem a45680 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45680 ⟨trivial, a45679, trivial⟩

theorem a45681 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1142.g45681 ⟨trivial, a45680, trivial, trivial, trivial⟩

theorem a45682 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45682 ⟨trivial, a45681, trivial⟩

theorem a45683 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1142.g45683 ⟨trivial, a45682, trivial, a45678, trivial⟩

theorem a45684 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1142.g45684 ⟨a45683, trivial⟩

theorem a45685 : GoodAt (mkPar 12 5) tab12 [6, 4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1142.g45685 ⟨trivial, a45684, trivial, trivial, trivial, trivial, a45670, trivial⟩

theorem a45686 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1142.g45686 ⟨a45685, a45664, trivial, a45639, trivial, trivial, a45617, trivial⟩

theorem a45687 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1142.g45687 ⟨a45686, a45603, trivial, trivial, a45584, trivial⟩

theorem a45688 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1142.g45688 ⟨a45687, trivial, trivial, a45564, trivial⟩

theorem a45689 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1142.g45689 ⟨a45688, a45526, trivial⟩

theorem a45690 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1142.g45690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45691 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1142.g45691 ⟨a45690, trivial, trivial, trivial⟩

theorem a45692 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45692 ⟨trivial, a45691, trivial⟩

theorem a45693 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1142.g45693 ⟨trivial, trivial, a45692, trivial⟩

theorem a45694 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1142.g45694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45695 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1142.g45695 ⟨a45694, a45693, trivial⟩

theorem a45696 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1142.g45696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45697 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1142.g45697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45698 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1142.g45698 ⟨a45697, a45696, trivial⟩

theorem a45699 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1142.g45699 ⟨trivial, trivial, trivial, trivial⟩

theorem a45700 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45700 ⟨trivial, a45699, trivial⟩

theorem a45701 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1142.g45701 ⟨trivial, a45700, trivial, trivial, trivial, trivial, trivial⟩

theorem a45702 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1142.g45702 ⟨a45701, trivial, a45698, trivial⟩

theorem a45703 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1142.g45703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45704 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45704 ⟨trivial, a45703, trivial⟩

theorem a45705 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1142.g45705 ⟨trivial, a45704, trivial, trivial, trivial, trivial, trivial⟩

theorem a45706 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1142.g45706 ⟨a45705, a45702, trivial⟩

theorem a45707 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45707 ⟨trivial, a45706, trivial⟩

theorem a45708 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1142.g45708 ⟨trivial, trivial, trivial, trivial⟩

theorem a45709 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1142.g45709 ⟨trivial, trivial, trivial, trivial⟩

theorem a45710 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45710 ⟨trivial, a45709, trivial⟩

theorem a45711 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1142.g45711 ⟨trivial, a45710, trivial, trivial, trivial⟩

theorem a45712 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1142.g45712 ⟨trivial, trivial, trivial, trivial⟩

theorem a45713 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1142.g45713 ⟨trivial, trivial, trivial, trivial⟩

theorem a45714 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45714 ⟨trivial, a45713, trivial⟩

theorem a45715 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1142.g45715 ⟨trivial, a45714, trivial, a45712, trivial⟩

theorem a45716 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1142.g45716 ⟨trivial, a45715, trivial⟩

theorem a45717 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1142.g45717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45718 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1142.g45718 ⟨a45717, a45716, a45711, trivial⟩

theorem a45719 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1142.g45719 ⟨a45718, trivial⟩

theorem a45720 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1143.g45720 ⟨trivial, a45719, trivial, trivial, trivial, trivial, a45708, trivial⟩

theorem a45721 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1143.g45721 ⟨a45720, a45707, trivial, trivial, a45695, trivial⟩

theorem a45722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1143.g45722 ⟨a45721, trivial, trivial⟩

theorem a45723 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1143.g45723 ⟨a45722, trivial, trivial⟩

theorem a45724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1143.g45724 ⟨trivial, trivial, trivial⟩

theorem a45725 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1143.g45725 ⟨trivial, trivial, a45724, trivial⟩

theorem a45726 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45726 ⟨trivial, a45725, trivial⟩

theorem a45727 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45727 ⟨trivial, a45726, trivial⟩

theorem a45728 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1143.g45728 ⟨trivial, a45727, trivial, trivial, trivial⟩

theorem a45729 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1143.g45729 ⟨a45728, trivial, trivial⟩

theorem a45730 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1143.g45730 ⟨trivial, trivial, trivial⟩

theorem a45731 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45731 ⟨trivial, a45730, trivial⟩

theorem a45732 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1143.g45732 ⟨trivial, a45731, trivial, trivial, trivial⟩

theorem a45733 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1143.g45733 ⟨a45732, trivial, trivial⟩

theorem a45734 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45734 ⟨trivial, a45733, trivial⟩

theorem a45735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1143.g45735 ⟨trivial, trivial, trivial⟩

theorem a45736 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1143.g45736 ⟨trivial, trivial, a45735, trivial⟩

theorem a45737 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45737 ⟨trivial, a45736, trivial⟩

theorem a45738 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45738 ⟨trivial, a45737, trivial⟩

theorem a45739 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1143.g45739 ⟨trivial, a45738, trivial, trivial⟩

theorem a45740 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1143.g45740 ⟨trivial, trivial, trivial, trivial⟩

theorem a45741 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45741 ⟨trivial, a45740, trivial⟩

theorem a45742 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45742 ⟨trivial, a45741, trivial⟩

theorem a45743 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1143.g45743 ⟨trivial, a45742, trivial, trivial⟩

theorem a45744 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45744 ⟨trivial, a45743, trivial⟩

theorem a45745 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1143.g45745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45746 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1143.g45746 ⟨a45745, a45744, trivial, trivial, trivial, a45739, trivial⟩

theorem a45747 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1143.g45747 ⟨a45746, a45734, trivial, trivial, a45729, trivial⟩

theorem a45748 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1143.g45748 ⟨a45747, a45723, trivial⟩

theorem a45749 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1143.g45749 ⟨trivial, trivial, trivial⟩

theorem a45750 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1143.g45750 ⟨trivial, trivial, trivial, trivial⟩

theorem a45751 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1143.g45751 ⟨trivial, trivial, trivial⟩

theorem a45752 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45752 ⟨trivial, a45751, trivial⟩

theorem a45753 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1143.g45753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45754 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1143.g45754 ⟨trivial, trivial, a45753, trivial⟩

theorem a45755 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1143.g45755 ⟨trivial, a45754, trivial⟩

theorem a45756 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1143.g45756 ⟨trivial, a45755, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45757 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1143.g45757 ⟨a45756, a45752, trivial, trivial, trivial, a45750, trivial⟩

theorem a45758 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1143.g45758 ⟨a45757, trivial, trivial, a45749, trivial⟩

theorem a45759 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1143.g45759 ⟨a45758, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
