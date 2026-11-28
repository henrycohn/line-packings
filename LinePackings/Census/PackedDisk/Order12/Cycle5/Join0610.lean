module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2440
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2441
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2442
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2443
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0609

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a97600 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2440.g97600 ⟨a97599, trivial, trivial⟩

theorem a97601 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2440.g97601 ⟨trivial, a97600, trivial⟩

theorem a97602 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2440.g97602 ⟨trivial, trivial, trivial, trivial⟩

theorem a97603 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2440.g97603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a97602, trivial⟩

theorem a97604 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2440.g97604 ⟨a97603, a97601, a97598, a97597, trivial⟩

theorem a97605 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2440.g97605 ⟨trivial, trivial, trivial⟩

theorem a97606 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2440.g97606 ⟨trivial, trivial, trivial, trivial⟩

theorem a97607 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2440.g97607 ⟨trivial, a97606, trivial⟩

theorem a97608 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2440.g97608 ⟨trivial, trivial, a97607, trivial⟩

theorem a97609 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2440.g97609 ⟨trivial, trivial, trivial, trivial⟩

theorem a97610 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2440.g97610 ⟨trivial, a97609, trivial⟩

theorem a97611 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2440.g97611 ⟨trivial, a97610, trivial⟩

theorem a97612 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2440.g97612 ⟨trivial, a97611, a97608, a97605, trivial⟩

theorem a97613 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2440.g97613 ⟨trivial, trivial, trivial, trivial⟩

theorem a97614 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2440.g97614 ⟨trivial, trivial, a97613, trivial⟩

theorem a97615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2440.g97615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97616 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2440.g97616 ⟨trivial, trivial, trivial⟩

theorem a97617 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2440.g97617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97618 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2440.g97618 ⟨a97617, a97616, a97615, trivial⟩

theorem a97619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2440.g97619 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97620 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2440.g97620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97621 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2440.g97621 ⟨a97620, trivial, trivial, trivial, trivial, a97619, trivial⟩

theorem a97622 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2440.g97622 ⟨a97621, a97618, trivial⟩

theorem a97623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2440.g97623 ⟨trivial, a97622, trivial⟩

theorem a97624 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2440.g97624 ⟨trivial, trivial, trivial, trivial⟩

theorem a97625 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2440.g97625 ⟨trivial, a97624, trivial⟩

theorem a97626 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2440.g97626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97627 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2440.g97627 ⟨trivial, trivial, trivial, trivial⟩

theorem a97628 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2440.g97628 ⟨trivial, trivial, a97627, trivial⟩

theorem a97629 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2440.g97629 ⟨trivial, a97628, trivial⟩

theorem a97630 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2440.g97630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97631 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2440.g97631 ⟨a97630, a97629, trivial, a97626, trivial, trivial, a97625, trivial⟩

theorem a97632 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2440.g97632 ⟨a97631, a97623, trivial, trivial⟩

theorem a97633 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2440.g97633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97634 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2440.g97634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2440.g97635 ⟨a97634, trivial, a97633, trivial⟩

theorem a97636 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2440.g97636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2440.g97637 ⟨a97636, a97635, trivial⟩

theorem a97638 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2440.g97638 ⟨trivial, a97637, trivial⟩

theorem a97639 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2440.g97639 ⟨trivial, trivial, trivial, trivial⟩

theorem a97640 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97640 ⟨trivial, a97639, trivial⟩

theorem a97641 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2441.g97641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97642 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2441.g97642 ⟨a97641, a97640, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97643 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2441.g97643 ⟨a97642, a97638, trivial, trivial⟩

theorem a97644 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97644 ⟨trivial, a97643, trivial⟩

theorem a97645 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2441.g97645 ⟨trivial, trivial, trivial⟩

theorem a97646 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97646 ⟨trivial, a97645, trivial⟩

theorem a97647 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2441.g97647 ⟨trivial, a97646, trivial, trivial, trivial⟩

theorem a97648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2441.g97648 ⟨trivial, trivial, trivial, trivial⟩

theorem a97649 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97649 ⟨trivial, a97648, trivial⟩

theorem a97650 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2441.g97650 ⟨trivial, a97649, trivial, trivial, trivial⟩

theorem a97651 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97651 ⟨trivial, a97650, trivial⟩

theorem a97652 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2441.g97652 ⟨trivial, a97651, trivial, trivial, trivial, trivial, a97647, trivial⟩

theorem a97653 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2441.g97653 ⟨a97652, a97644, trivial, a97632, trivial⟩

theorem a97654 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2441.g97654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97655 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97655 ⟨trivial, a97654, trivial⟩

theorem a97656 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2441.g97656 ⟨a97655, a97653, trivial⟩

theorem a97657 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2441.g97657 ⟨trivial, trivial, trivial, trivial⟩

theorem a97658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97658 ⟨trivial, a97657, trivial⟩

theorem a97659 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97659 ⟨trivial, a97658, trivial⟩

theorem a97660 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2441.g97660 ⟨trivial, a97659, trivial, trivial⟩

theorem a97661 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2441.g97661 ⟨trivial, trivial, trivial, trivial⟩

theorem a97662 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97662 ⟨trivial, a97661, trivial⟩

theorem a97663 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2441.g97663 ⟨trivial, a97662, trivial, trivial, a97660, trivial⟩

theorem a97664 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2441.g97664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97665 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2441.g97665 ⟨trivial, trivial, trivial, trivial⟩

theorem a97666 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97666 ⟨trivial, a97665, trivial⟩

theorem a97667 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97667 ⟨trivial, a97666, trivial⟩

theorem a97668 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2441.g97668 ⟨trivial, a97667, trivial, trivial, trivial⟩

theorem a97669 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2441.g97669 ⟨trivial, trivial, trivial, trivial⟩

theorem a97670 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97670 ⟨trivial, a97669, trivial⟩

theorem a97671 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97671 ⟨trivial, a97670, trivial⟩

theorem a97672 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2441.g97672 ⟨trivial, a97671, trivial, trivial, trivial⟩

theorem a97673 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97673 ⟨trivial, a97672, trivial⟩

theorem a97674 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2441.g97674 ⟨trivial, a97673, trivial, trivial, a97668, trivial⟩

theorem a97675 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2441.g97675 ⟨trivial, a97674, trivial⟩

theorem a97676 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2441.g97676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97677 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2441.g97677 ⟨a97676, trivial⟩

theorem a97678 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block2441.g97678 ⟨a97677, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97679 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2441.g97679 ⟨a97678, a97675, trivial, a97664, trivial, trivial, trivial, trivial, a97663, trivial⟩

theorem a97680 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2442.g97680 ⟨a97679, a97656, a97614, a97612, trivial, trivial, a97604, trivial⟩

theorem a97681 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2442.g97681 ⟨a97680, a97588, a97466, a97461, trivial⟩

theorem a97682 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2442.g97682 ⟨trivial, trivial, trivial⟩

theorem a97683 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2442.g97683 ⟨trivial, a97682, trivial, trivial⟩

theorem a97684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2442.g97684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97685 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2442.g97685 ⟨a97684, trivial, trivial⟩

theorem a97686 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2442.g97686 ⟨trivial, trivial, a97685, trivial⟩

theorem a97687 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2442.g97687 ⟨trivial, a97686, trivial⟩

theorem a97688 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2442.g97688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97689 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2442.g97689 ⟨trivial, a97688, trivial⟩

theorem a97690 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2442.g97690 ⟨trivial, a97689, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97691 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2442.g97691 ⟨a97690, a97687, trivial, a97683, trivial⟩

theorem a97692 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2442.g97692 ⟨trivial, a97691, trivial⟩

theorem a97693 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2442.g97693 ⟨a97692, a97681, trivial⟩

theorem a97694 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2442.g97694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97695 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2442.g97695 ⟨trivial, trivial, a97694, trivial, trivial⟩

theorem a97696 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2442.g97696 ⟨a97695, trivial, trivial⟩

theorem a97697 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2442.g97697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2442.g97698 ⟨a97697, trivial, trivial⟩

theorem a97699 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2442.g97699 ⟨trivial, a97698, trivial⟩

theorem a97700 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2442.g97700 ⟨trivial, trivial, trivial⟩

theorem a97701 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2442.g97701 ⟨trivial, a97700, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97702 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2442.g97702 ⟨a97701, a97699, a97696, trivial⟩

theorem a97703 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2442.g97703 ⟨trivial, trivial, trivial, trivial⟩

theorem a97704 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2442.g97704 ⟨trivial, trivial, trivial, a97703, trivial, trivial⟩

theorem a97705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2442.g97705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97706 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2442.g97706 ⟨a97705, trivial, trivial⟩

theorem a97707 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2442.g97707 ⟨trivial, a97706, trivial⟩

theorem a97708 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2442.g97708 ⟨trivial, trivial, a97707, trivial⟩

theorem a97709 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2442.g97709 ⟨trivial, trivial, trivial, trivial⟩

theorem a97710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2442.g97710 ⟨trivial, a97709, trivial⟩

theorem a97711 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2442.g97711 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97712 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2442.g97712 ⟨trivial, trivial, trivial, a97711, trivial⟩

theorem a97713 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2442.g97713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97714 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2442.g97714 ⟨a97713, trivial, a97712, trivial, trivial, a97710, trivial⟩

theorem a97715 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2442.g97715 ⟨a97714, trivial, trivial⟩

theorem a97716 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2442.g97716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97717 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2442.g97717 ⟨a97716, trivial, trivial⟩

theorem a97718 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2442.g97718 ⟨trivial, a97717, trivial⟩

theorem a97719 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2442.g97719 ⟨trivial, trivial, trivial, trivial⟩

theorem a97720 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2443.g97720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a97719, trivial⟩

theorem a97721 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2443.g97721 ⟨a97720, a97718, a97715, trivial⟩

theorem a97722 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97722 ⟨trivial, a97721, trivial⟩

theorem a97723 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2443.g97723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97724 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2443.g97724 ⟨trivial, trivial, trivial, trivial⟩

theorem a97725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97725 ⟨trivial, a97724, trivial⟩

theorem a97726 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97726 ⟨trivial, a97725, trivial⟩

theorem a97727 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2443.g97727 ⟨trivial, a97726, trivial, trivial⟩

theorem a97728 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2443.g97728 ⟨trivial, trivial, trivial, trivial⟩

theorem a97729 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97729 ⟨trivial, a97728, trivial⟩

theorem a97730 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2443.g97730 ⟨trivial, a97729, trivial, a97727, trivial⟩

theorem a97731 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97731 ⟨trivial, a97730, trivial⟩

theorem a97732 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2443.g97732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97733 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block2443.g97733 ⟨a97732, a97731, trivial, trivial, trivial, trivial, trivial, trivial, a97723, trivial⟩

theorem a97734 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2443.g97734 ⟨a97733, a97722, a97708, a97704, a97702, trivial⟩

theorem a97735 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2443.g97735 ⟨trivial, trivial, trivial, trivial⟩

theorem a97736 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2443.g97736 ⟨trivial, trivial, trivial, trivial⟩

theorem a97737 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2443.g97737 ⟨trivial, trivial, a97736, trivial⟩

theorem a97738 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2443.g97738 ⟨trivial, trivial, trivial, trivial⟩

theorem a97739 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97739 ⟨trivial, a97738, trivial⟩

theorem a97740 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2443.g97740 ⟨trivial, a97739, a97737, a97735, trivial⟩

theorem a97741 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2443.g97741 ⟨trivial, trivial, trivial, trivial⟩

theorem a97742 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2443.g97742 ⟨trivial, trivial, trivial, trivial⟩

theorem a97743 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97743 ⟨trivial, a97742, trivial⟩

theorem a97744 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2443.g97744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97745 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2443.g97745 ⟨a97744, a97743, trivial, a97741, trivial⟩

theorem a97746 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2443.g97746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97747 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97747 ⟨trivial, a97746, trivial⟩

theorem a97748 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2443.g97748 ⟨a97747, trivial⟩

theorem a97749 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2443.g97749 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97750 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2443.g97750 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97751 : GoodAt (mkPar 12 5) tab12 [1, 2, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97751 ⟨trivial, a97750, trivial⟩

theorem a97752 : GoodAt (mkPar 12 5) tab12 [2, 6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2443.g97752 ⟨trivial, a97751, a97749, trivial⟩

theorem a97753 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2443.g97753 ⟨a97752, a97748, a97745, trivial⟩

theorem a97754 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2443.g97754 ⟨trivial, trivial, trivial⟩

theorem a97755 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2443.g97755 ⟨trivial, a97754, trivial⟩

theorem a97756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2443.g97756 ⟨trivial, a97755, trivial, trivial, trivial, trivial⟩

theorem a97757 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2443.g97757 ⟨a97756, trivial, trivial⟩

theorem a97758 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2443.g97758 ⟨trivial, trivial, trivial, trivial⟩

theorem a97759 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2443.g97759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
