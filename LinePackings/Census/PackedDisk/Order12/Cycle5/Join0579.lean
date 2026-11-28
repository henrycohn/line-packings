module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2316
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2317
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2318
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2319
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0577
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0578

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a92640 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92640 ⟨trivial, a92639, trivial⟩

theorem a92641 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2316.g92641 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92642 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2316.g92642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2316.g92643 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92644 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92644 ⟨trivial, a92643, trivial⟩

theorem a92645 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2316.g92645 ⟨trivial, trivial, a92644, trivial, trivial⟩

theorem a92646 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92646 ⟨trivial, a92645, trivial⟩

theorem a92647 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2316.g92647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92648 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2316.g92648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92647, trivial⟩

theorem a92649 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 14 Block2316.g92649 ⟨a92648, a92646, a92642, a92641, a92640, trivial, trivial, trivial, a92638, trivial⟩

theorem a92650 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2316.g92650 ⟨a92649, trivial, a92627, trivial, trivial⟩

theorem a92651 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2316.g92651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92652 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2316.g92652 ⟨a92651, trivial, trivial, trivial, trivial⟩

theorem a92653 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92653 ⟨trivial, a92652, trivial⟩

theorem a92654 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2316.g92654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2316.g92655 ⟨a92654, a92653, trivial, trivial, trivial⟩

theorem a92656 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92656 ⟨trivial, a92655, trivial⟩

theorem a92657 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2316.g92657 ⟨trivial, a92656, trivial, trivial⟩

theorem a92658 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92658 ⟨trivial, a92657, trivial⟩

theorem a92659 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2316.g92659 ⟨trivial, trivial, trivial⟩

theorem a92660 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2316.g92660 ⟨trivial, trivial, trivial, trivial⟩

theorem a92661 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2316.g92661 ⟨trivial, trivial, trivial, trivial⟩

theorem a92662 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2316.g92662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a92661, trivial⟩

theorem a92663 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2316.g92663 ⟨a92662, trivial, trivial, trivial⟩

theorem a92664 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92664 ⟨trivial, a92663, trivial⟩

theorem a92665 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2316.g92665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92666 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2316.g92666 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92667 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92667 ⟨trivial, a92666, trivial⟩

theorem a92668 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2316.g92668 ⟨trivial, a92667, trivial, trivial, trivial, trivial, trivial, a92665, trivial⟩

theorem a92669 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2316.g92669 ⟨a92668, a92664, a92660, trivial, trivial⟩

theorem a92670 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92670 ⟨trivial, a92669, trivial⟩

theorem a92671 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2316.g92671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92672 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2316.g92672 ⟨a92671, a92670, a92659, trivial⟩

theorem a92673 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2316.g92673 ⟨trivial, trivial, trivial, trivial⟩

theorem a92674 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2316.g92674 ⟨trivial, trivial, trivial, trivial, a92673, trivial⟩

theorem a92675 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2316.g92675 ⟨trivial, trivial, trivial, trivial⟩

theorem a92676 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2316.g92676 ⟨trivial, a92675, trivial⟩

theorem a92677 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2316.g92677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92678 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2316.g92678 ⟨a92677, a92676, a92674, trivial⟩

theorem a92679 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2316.g92679 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92680 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92680 ⟨trivial, a92679, trivial⟩

theorem a92681 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92681 ⟨trivial, a92680, trivial⟩

theorem a92682 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92682 ⟨trivial, a92681, trivial⟩

theorem a92683 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2317.g92683 ⟨trivial, trivial, trivial, a92682, trivial⟩

theorem a92684 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2317.g92684 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92685 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2317.g92685 ⟨a92684, a92683, trivial⟩

theorem a92686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2317.g92686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92687 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2317.g92687 ⟨trivial, trivial, trivial, a92686, trivial⟩

theorem a92688 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92688 ⟨trivial, a92687, trivial⟩

theorem a92689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2317.g92689 ⟨trivial, trivial, a92688, trivial⟩

theorem a92690 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2317.g92690 ⟨trivial, trivial, trivial⟩

theorem a92691 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92691 ⟨trivial, a92690, trivial⟩

theorem a92692 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2317.g92692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92693 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2317.g92693 ⟨a92692, a92691, trivial, trivial, trivial, trivial, a92689, trivial⟩

theorem a92694 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2317.g92694 ⟨a92693, a92685, trivial, trivial⟩

theorem a92695 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92695 ⟨trivial, a92694, trivial⟩

theorem a92696 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2317.g92696 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92697 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92697 ⟨trivial, a92696, trivial⟩

theorem a92698 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2317.g92698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92699 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2317.g92699 ⟨a92698, trivial, a92697, trivial, trivial⟩

theorem a92700 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2317.g92700 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92701 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2317.g92701 ⟨trivial, trivial, a92700, trivial⟩

theorem a92702 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2317.g92702 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92703 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2317.g92703 ⟨trivial, trivial, trivial, trivial⟩

theorem a92704 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2317.g92704 ⟨trivial, trivial, trivial⟩

theorem a92705 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92705 ⟨trivial, a92704, trivial⟩

theorem a92706 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92706 ⟨trivial, a92705, trivial⟩

theorem a92707 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2317.g92707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92708 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2317.g92708 ⟨a92707, a92706, a92703, trivial, trivial⟩

theorem a92709 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92709 ⟨trivial, a92708, trivial⟩

theorem a92710 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2317.g92710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92711 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2317.g92711 ⟨a92710, a92709, trivial, a92702, a92701, trivial, trivial, trivial, a92699, trivial⟩

theorem a92712 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2317.g92712 ⟨a92711, a92695, a92678, trivial, trivial⟩

theorem a92713 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2317.g92713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92714 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92714 ⟨trivial, a92713, trivial⟩

theorem a92715 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2317.g92715 ⟨a92714, a92712, trivial⟩

theorem a92716 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2317.g92716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92717 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2317.g92717 ⟨trivial, trivial, a92716, trivial⟩

theorem a92718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2317.g92718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92719 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2317.g92719 ⟨trivial, a92718, trivial⟩

theorem a92720 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2318.g92720 ⟨trivial, trivial, a92719, trivial, trivial⟩

theorem a92721 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92721 ⟨trivial, a92720, trivial⟩

theorem a92722 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2318.g92722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92723 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2318.g92723 ⟨a92722, a92721, trivial, a92717, trivial, trivial⟩

theorem a92724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2318.g92724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92725 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92725 ⟨trivial, a92724, trivial⟩

theorem a92726 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2318.g92726 ⟨trivial, a92725, trivial, trivial⟩

theorem a92727 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92727 ⟨trivial, a92726, trivial⟩

theorem a92728 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2318.g92728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92729 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92729 ⟨trivial, a92728, trivial⟩

theorem a92730 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2318.g92730 ⟨trivial, a92729, trivial, trivial⟩

theorem a92731 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2318.g92731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92732 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2318.g92732 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92733 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92733 ⟨trivial, a92732, trivial⟩

theorem a92734 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2318.g92734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92735 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2318.g92735 ⟨a92734, trivial, a92733, trivial, trivial⟩

theorem a92736 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92736 ⟨trivial, a92735, trivial⟩

theorem a92737 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2318.g92737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92738 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2318.g92738 ⟨a92737, a92736, trivial, a92731, trivial, trivial⟩

theorem a92739 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92739 ⟨trivial, a92738, trivial⟩

theorem a92740 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2318.g92740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92741 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block2318.g92741 ⟨a92740, a92739, trivial, a92730, a92727, trivial, trivial, trivial, trivial, a92723, trivial⟩

theorem a92742 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2318.g92742 ⟨a92741, a92715, trivial, a92672, a92658, trivial, trivial, a92650, trivial⟩

theorem a92743 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2318.g92743 ⟨a92742, a92622, a92463, trivial, trivial⟩

theorem a92744 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2318.g92744 ⟨trivial, trivial, trivial, trivial⟩

theorem a92745 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92745 ⟨trivial, a92744, trivial⟩

theorem a92746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2318.g92746 ⟨a92745, trivial⟩

theorem a92747 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2318.g92747 ⟨trivial, trivial, trivial, trivial⟩

theorem a92748 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92748 ⟨trivial, a92747, trivial⟩

theorem a92749 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2318.g92749 ⟨trivial, a92748, trivial, trivial⟩

theorem a92750 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2318.g92750 ⟨a92749, a92746, trivial⟩

theorem a92751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2318.g92751 ⟨trivial, trivial, trivial⟩

theorem a92752 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92752 ⟨trivial, a92751, trivial⟩

theorem a92753 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2318.g92753 ⟨trivial, trivial, trivial⟩

theorem a92754 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2318.g92754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92755 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2318.g92755 ⟨a92754, trivial, a92753, trivial⟩

theorem a92756 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2318.g92756 ⟨trivial, trivial, trivial⟩

theorem a92757 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2318.g92757 ⟨trivial, a92756, trivial⟩

theorem a92758 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2318.g92758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92759 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2318.g92759 ⟨trivial, trivial, trivial, trivial, trivial, a92758, trivial⟩

theorem a92760 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2319.g92760 ⟨a92759, a92757, trivial, trivial, trivial, a92755, trivial⟩

theorem a92761 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2319.g92761 ⟨a92760, a92752, trivial, trivial⟩

theorem a92762 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2319.g92762 ⟨trivial, trivial, trivial⟩

theorem a92763 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2319.g92763 ⟨trivial, trivial, trivial⟩

theorem a92764 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2319.g92764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92765 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2319.g92765 ⟨a92764, trivial, a92763, trivial⟩

theorem a92766 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2319.g92766 ⟨trivial, trivial, trivial⟩

theorem a92767 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92767 ⟨trivial, a92766, trivial⟩

theorem a92768 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2319.g92768 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92769 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2319.g92769 ⟨trivial, trivial, trivial, trivial, trivial, a92768, trivial⟩

theorem a92770 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2319.g92770 ⟨a92769, a92767, trivial, trivial, trivial, a92765, trivial⟩

theorem a92771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2319.g92771 ⟨a92770, a92762, trivial, trivial⟩

theorem a92772 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92772 ⟨trivial, a92771, trivial⟩

theorem a92773 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2319.g92773 ⟨trivial, trivial, trivial, trivial⟩

theorem a92774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2319.g92774 ⟨a92773, a92772, a92761, trivial⟩

theorem a92775 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2319.g92775 ⟨trivial, trivial, trivial, trivial⟩

theorem a92776 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2319.g92776 ⟨trivial, trivial, trivial, trivial⟩

theorem a92777 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2319.g92777 ⟨trivial, trivial, a92776, a92775, trivial⟩

theorem a92778 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2319.g92778 ⟨a92777, a92774, trivial⟩

theorem a92779 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2319.g92779 ⟨trivial, trivial, trivial, trivial⟩

theorem a92780 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92780 ⟨trivial, a92779, trivial⟩

theorem a92781 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2319.g92781 ⟨a92780, trivial⟩

theorem a92782 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2319.g92782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92783 ⟨trivial, a92782, trivial⟩

theorem a92784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92784 ⟨trivial, a92783, trivial⟩

theorem a92785 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92785 ⟨trivial, a92784, trivial⟩

theorem a92786 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2319.g92786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92787 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2319.g92787 ⟨a92786, trivial, trivial, a92785, trivial⟩

theorem a92788 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2319.g92788 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92789 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2319.g92789 ⟨a92788, a92787, trivial⟩

theorem a92790 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2319.g92790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92791 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2319.g92791 ⟨trivial, trivial, trivial, a92790, trivial⟩

theorem a92792 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92792 ⟨trivial, a92791, trivial⟩

theorem a92793 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2319.g92793 ⟨trivial, trivial, a92792, trivial⟩

theorem a92794 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2319.g92794 ⟨trivial, trivial, trivial⟩

theorem a92795 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2319.g92795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92796 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92796 ⟨trivial, a92795, trivial⟩

theorem a92797 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2319.g92797 ⟨trivial, trivial, a92796, trivial⟩

theorem a92798 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2319.g92798 ⟨trivial, a92797, trivial⟩

theorem a92799 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2319.g92799 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
