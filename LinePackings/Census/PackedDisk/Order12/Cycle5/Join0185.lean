module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0740
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0741
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0742
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0743
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0179
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0182
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0183
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0184

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a29600 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29600 ⟨trivial, a29599, trivial⟩

theorem a29601 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0740.g29601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29602 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0740.g29602 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29603 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29603 ⟨trivial, a29602, trivial⟩

theorem a29604 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0740.g29604 ⟨trivial, a29603, trivial, trivial, trivial, trivial⟩

theorem a29605 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29605 ⟨trivial, a29604, trivial⟩

theorem a29606 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0740.g29606 ⟨trivial, a29605, trivial, trivial, trivial, trivial, trivial, a29601, trivial⟩

theorem a29607 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0740.g29607 ⟨a29606, a29600, trivial, trivial, trivial, a29589, trivial⟩

theorem a29608 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0740.g29608 ⟨a29607, a29575, a29482, trivial⟩

theorem a29609 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0740.g29609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0740.g29610 ⟨a29609, trivial, trivial⟩

theorem a29611 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29611 ⟨trivial, a29610, trivial⟩

theorem a29612 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0740.g29612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29613 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0740.g29613 ⟨a29612, a29611, trivial, trivial⟩

theorem a29614 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0740.g29614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29615 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0740.g29615 ⟨a29614, trivial, trivial⟩

theorem a29616 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29616 ⟨trivial, a29615, trivial⟩

theorem a29617 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0740.g29617 ⟨trivial, a29616, trivial, trivial⟩

theorem a29618 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29618 ⟨trivial, a29617, trivial⟩

theorem a29619 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0740.g29619 ⟨trivial, a29618, a29613, trivial⟩

theorem a29620 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29620 ⟨trivial, a29619, trivial⟩

theorem a29621 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0740.g29621 ⟨a29620, a29608, trivial⟩

theorem a29622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0740.g29622 ⟨trivial, trivial, trivial, trivial⟩

theorem a29623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0740.g29623 ⟨trivial, trivial, a29622, trivial⟩

theorem a29624 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0740.g29624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29625 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0740.g29625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29626 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0740.g29626 ⟨trivial, trivial, trivial⟩

theorem a29627 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29627 ⟨trivial, a29626, trivial⟩

theorem a29628 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0740.g29628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29629 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0740.g29629 ⟨a29628, a29627, a29625, a29624, trivial, trivial, a29623, trivial⟩

theorem a29630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0740.g29630 ⟨a29629, trivial, trivial⟩

theorem a29631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29631 ⟨trivial, a29630, trivial⟩

theorem a29632 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0740.g29632 ⟨trivial, trivial, trivial, trivial⟩

theorem a29633 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0740.g29633 ⟨trivial, a29632, trivial⟩

theorem a29634 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0740.g29634 ⟨trivial, a29633, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29635 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0740.g29635 ⟨a29634, a29631, trivial, trivial⟩

theorem a29636 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0740.g29636 ⟨trivial, trivial, trivial, trivial⟩

theorem a29637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0740.g29637 ⟨trivial, trivial, trivial, trivial⟩

theorem a29638 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0740.g29638 ⟨trivial, trivial, trivial, trivial⟩

theorem a29639 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0740.g29639 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29640 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0741.g29640 ⟨a29639, trivial, a29638, trivial, trivial, trivial, a29637, trivial⟩

theorem a29641 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0741.g29641 ⟨a29640, trivial, trivial⟩

theorem a29642 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29642 ⟨trivial, a29641, trivial⟩

theorem a29643 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0741.g29643 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29644 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0741.g29644 ⟨trivial, trivial, trivial, trivial⟩

theorem a29645 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29645 ⟨trivial, a29644, trivial⟩

theorem a29646 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 183 Block0741.g29646 ⟨trivial, a29645, trivial, trivial, a29643, trivial, trivial, trivial, trivial⟩

theorem a29647 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0741.g29647 ⟨a29646, a29642, trivial, trivial⟩

theorem a29648 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29648 ⟨trivial, a29647, trivial⟩

theorem a29649 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0741.g29649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29650 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0741.g29650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a29649, trivial⟩

theorem a29651 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0741.g29651 ⟨a29650, a29648, a29636, a29635, trivial⟩

theorem a29652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0741.g29652 ⟨trivial, trivial, trivial, trivial⟩

theorem a29653 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29653 ⟨trivial, a29652, trivial⟩

theorem a29654 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0741.g29654 ⟨trivial, a29653, trivial, trivial⟩

theorem a29655 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29655 ⟨trivial, a29654, trivial⟩

theorem a29656 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0741.g29656 ⟨trivial, trivial, a29655, trivial⟩

theorem a29657 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0741.g29657 ⟨trivial, trivial, trivial, trivial⟩

theorem a29658 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29658 ⟨trivial, a29657, trivial⟩

theorem a29659 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0741.g29659 ⟨trivial, a29658, trivial, trivial⟩

theorem a29660 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29660 ⟨trivial, a29659, trivial⟩

theorem a29661 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29661 ⟨trivial, a29660, trivial⟩

theorem a29662 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0741.g29662 ⟨trivial, a29661, a29656, trivial⟩

theorem a29663 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0741.g29663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29664 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0741.g29664 ⟨a29663, trivial, trivial⟩

theorem a29665 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29665 ⟨trivial, a29664, trivial⟩

theorem a29666 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0741.g29666 ⟨trivial, a29665, trivial, trivial, trivial⟩

theorem a29667 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0741.g29667 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29668 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29668 ⟨trivial, a29667, trivial⟩

theorem a29669 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0741.g29669 ⟨trivial, a29668, a29666, trivial⟩

theorem a29670 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0741.g29670 ⟨trivial, trivial, trivial, trivial⟩

theorem a29671 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29671 ⟨trivial, a29670, trivial⟩

theorem a29672 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0741.g29672 ⟨a29671, trivial⟩

theorem a29673 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0741.g29673 ⟨trivial, trivial, trivial, trivial⟩

theorem a29674 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0741.g29674 ⟨trivial, trivial, trivial, trivial⟩

theorem a29675 : GoodAt (mkPar 12 5) tab12 [1, 2, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0741.g29675 ⟨trivial, a29674, trivial⟩

theorem a29676 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0741.g29676 ⟨trivial, a29675, a29673, trivial⟩

theorem a29677 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0741.g29677 ⟨a29676, a29672, a29669, trivial⟩

theorem a29678 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0741.g29678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29679 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0741.g29679 ⟨a29678, trivial, trivial⟩

theorem a29680 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0742.g29680 ⟨trivial, trivial, a29679, trivial⟩

theorem a29681 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0742.g29681 ⟨trivial, trivial, trivial, trivial⟩

theorem a29682 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0742.g29682 ⟨trivial, trivial, a29681, trivial⟩

theorem a29683 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0742.g29683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29684 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0742.g29684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29685 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0742.g29685 ⟨trivial, trivial, trivial, trivial⟩

theorem a29686 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0742.g29686 ⟨trivial, trivial, trivial⟩

theorem a29687 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0742.g29687 ⟨trivial, a29686, trivial⟩

theorem a29688 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0742.g29688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29689 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0742.g29689 ⟨a29688, a29687, a29685, a29684, a29683, trivial, trivial, a29682, trivial⟩

theorem a29690 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0742.g29690 ⟨a29689, trivial, trivial⟩

theorem a29691 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0742.g29691 ⟨trivial, a29690, trivial⟩

theorem a29692 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0742.g29692 ⟨trivial, trivial, trivial⟩

theorem a29693 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0742.g29693 ⟨trivial, a29692, trivial⟩

theorem a29694 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0742.g29694 ⟨trivial, a29693, trivial, trivial⟩

theorem a29695 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0742.g29695 ⟨trivial, a29694, trivial⟩

theorem a29696 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0742.g29696 ⟨trivial, a29695, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29697 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0742.g29697 ⟨a29696, a29691, a29680, trivial, trivial⟩

theorem a29698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0742.g29698 ⟨trivial, trivial, trivial, trivial⟩

theorem a29699 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0742.g29699 ⟨trivial, trivial, a29698, trivial⟩

theorem a29700 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0742.g29700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29701 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0742.g29701 ⟨a29700, trivial, trivial⟩

theorem a29702 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0742.g29702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29703 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0742.g29703 ⟨a29702, trivial, trivial⟩

theorem a29704 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0742.g29704 ⟨trivial, a29703, trivial⟩

theorem a29705 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0742.g29705 ⟨trivial, a29704, a29701, trivial⟩

theorem a29706 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0742.g29706 ⟨trivial, trivial, trivial, trivial⟩

theorem a29707 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0742.g29707 ⟨trivial, trivial, a29706, trivial⟩

theorem a29708 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0742.g29708 ⟨trivial, trivial, trivial, trivial⟩

theorem a29709 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0742.g29709 ⟨trivial, trivial, trivial, trivial⟩

theorem a29710 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0742.g29710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29711 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 78 Block0742.g29711 ⟨a29710, trivial, a29709, a29708, trivial, trivial, trivial, a29707, trivial⟩

theorem a29712 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0742.g29712 ⟨a29711, trivial, trivial⟩

theorem a29713 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0742.g29713 ⟨trivial, a29712, trivial⟩

theorem a29714 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0742.g29714 ⟨trivial, trivial, trivial, trivial⟩

theorem a29715 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0742.g29715 ⟨trivial, a29714, trivial⟩

theorem a29716 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0742.g29716 ⟨trivial, a29715, trivial, trivial⟩

theorem a29717 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0742.g29717 ⟨trivial, trivial, trivial, trivial⟩

theorem a29718 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0742.g29718 ⟨trivial, a29717, trivial⟩

theorem a29719 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 159 Block0742.g29719 ⟨trivial, a29718, a29716, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29720 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0743.g29720 ⟨a29719, a29713, a29705, trivial, trivial⟩

theorem a29721 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29721 ⟨trivial, a29720, trivial⟩

theorem a29722 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0743.g29722 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29723 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0743.g29723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29724 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29724 ⟨trivial, a29723, trivial⟩

theorem a29725 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0743.g29725 ⟨trivial, a29724, trivial, trivial, trivial, trivial, a29722, trivial⟩

theorem a29726 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0743.g29726 ⟨a29725, a29721, a29699, a29697, trivial⟩

theorem a29727 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0743.g29727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29728 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29728 ⟨trivial, a29727, trivial⟩

theorem a29729 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0743.g29729 ⟨a29728, a29726, trivial⟩

theorem a29730 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0743.g29730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29731 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0743.g29731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29732 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29732 ⟨trivial, a29731, trivial⟩

theorem a29733 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0743.g29733 ⟨trivial, a29732, trivial, trivial, a29730, trivial⟩

theorem a29734 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0743.g29734 ⟨trivial, trivial, trivial, trivial⟩

theorem a29735 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0743.g29735 ⟨trivial, trivial, a29734, trivial⟩

theorem a29736 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0743.g29736 ⟨trivial, trivial, trivial, trivial⟩

theorem a29737 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29737 ⟨trivial, a29736, trivial⟩

theorem a29738 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0743.g29738 ⟨trivial, a29737, a29735, trivial⟩

theorem a29739 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0743.g29739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29740 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0743.g29740 ⟨trivial, trivial, a29739, trivial⟩

theorem a29741 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0743.g29741 ⟨trivial, trivial, trivial, trivial⟩

theorem a29742 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0743.g29742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29743 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0743.g29743 ⟨a29742, a29741, trivial, trivial⟩

theorem a29744 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29744 ⟨trivial, a29743, trivial⟩

theorem a29745 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0743.g29745 ⟨trivial, a29744, trivial, trivial, trivial, trivial⟩

theorem a29746 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0743.g29746 ⟨trivial, trivial, trivial⟩

theorem a29747 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0743.g29747 ⟨trivial, a29746, trivial, trivial⟩

theorem a29748 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0743.g29748 ⟨trivial, trivial, trivial, trivial⟩

theorem a29749 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0743.g29749 ⟨trivial, a29748, trivial, trivial⟩

theorem a29750 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29750 ⟨trivial, a29749, trivial⟩

theorem a29751 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0743.g29751 ⟨trivial, a29750, a29747, trivial, trivial, trivial⟩

theorem a29752 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29752 ⟨trivial, a29751, trivial⟩

theorem a29753 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0743.g29753 ⟨trivial, a29752, trivial, trivial, a29745, trivial⟩

theorem a29754 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0743.g29754 ⟨trivial, a29753, trivial⟩

theorem a29755 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0743.g29755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29756 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0743.g29756 ⟨a29755, a29754, a29740, a29738, trivial, trivial, trivial, trivial, a29733, trivial⟩

theorem a29757 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0743.g29757 ⟨a29756, a29729, a29677, a29662, trivial, trivial, trivial, a29651, trivial⟩

theorem a29758 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0743.g29758 ⟨a29757, a29621, a29351, trivial, trivial, a29322, trivial⟩

theorem a29759 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0743.g29759 ⟨a29758, a29178, a28740, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
