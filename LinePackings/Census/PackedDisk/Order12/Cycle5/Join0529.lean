module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2116
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2117
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2118
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2119
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0528

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a84640 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2116.g84640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84641 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2116.g84641 ⟨a84640, trivial, a84639, trivial⟩

theorem a84642 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84642 ⟨trivial, a84641, trivial⟩

theorem a84643 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2116.g84643 ⟨trivial, trivial, trivial⟩

theorem a84644 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2116.g84644 ⟨trivial, a84643, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84645 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2116.g84645 ⟨a84644, a84642, trivial, trivial, trivial⟩

theorem a84646 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2116.g84646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84647 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2116.g84647 ⟨a84646, a84645, trivial⟩

theorem a84648 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84648 ⟨trivial, a84647, trivial⟩

theorem a84649 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2116.g84649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84650 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2116.g84650 ⟨trivial, trivial, trivial, a84649, trivial⟩

theorem a84651 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2116.g84651 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2116.g84652 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84653 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84653 ⟨trivial, a84652, trivial⟩

theorem a84654 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2116.g84654 ⟨trivial, a84653, a84651, trivial⟩

theorem a84655 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84655 ⟨trivial, a84654, trivial⟩

theorem a84656 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2116.g84656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84657 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2116.g84657 ⟨a84656, a84655, trivial, trivial, trivial, trivial, trivial, a84650, trivial⟩

theorem a84658 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2116.g84658 ⟨a84657, a84648, trivial, trivial, a84638, trivial⟩

theorem a84659 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2116.g84659 ⟨a84658, a84626, trivial⟩

theorem a84660 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2116.g84660 ⟨trivial, trivial, trivial⟩

theorem a84661 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84661 ⟨trivial, a84660, trivial⟩

theorem a84662 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2116.g84662 ⟨a84661, a84659, trivial⟩

theorem a84663 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2116.g84663 ⟨trivial, trivial, trivial⟩

theorem a84664 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2116.g84664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84665 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2116.g84665 ⟨trivial, trivial, a84664, trivial⟩

theorem a84666 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84666 ⟨trivial, a84665, trivial⟩

theorem a84667 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2116.g84667 ⟨trivial, a84666, trivial, trivial, trivial, trivial⟩

theorem a84668 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2116.g84668 ⟨a84667, a84663, trivial, trivial⟩

theorem a84669 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84669 ⟨trivial, a84668, trivial⟩

theorem a84670 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2116.g84670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84671 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84671 ⟨trivial, a84670, trivial⟩

theorem a84672 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84672 ⟨trivial, a84671, trivial⟩

theorem a84673 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2116.g84673 ⟨trivial, a84672, trivial, trivial, trivial, trivial⟩

theorem a84674 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2116.g84674 ⟨a84673, a84669, trivial⟩

theorem a84675 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2116.g84675 ⟨trivial, trivial, trivial, trivial⟩

theorem a84676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2116.g84676 ⟨trivial, trivial, trivial, trivial⟩

theorem a84677 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2116.g84677 ⟨trivial, a84676, trivial⟩

theorem a84678 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2116.g84678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84679 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2116.g84679 ⟨a84678, a84677, a84675, trivial⟩

theorem a84680 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2117.g84680 ⟨a84679, trivial⟩

theorem a84681 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2117.g84681 ⟨trivial, trivial, trivial, trivial⟩

theorem a84682 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2117.g84682 ⟨trivial, trivial, trivial, trivial⟩

theorem a84683 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2117.g84683 ⟨trivial, a84682, trivial⟩

theorem a84684 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2117.g84684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84685 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2117.g84685 ⟨a84684, a84683, a84681, trivial⟩

theorem a84686 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2117.g84686 ⟨a84685, trivial⟩

theorem a84687 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2117.g84687 ⟨trivial, a84686, a84680, trivial⟩

theorem a84688 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2117.g84688 ⟨trivial, trivial, trivial⟩

theorem a84689 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2117.g84689 ⟨trivial, trivial, a84688, trivial⟩

theorem a84690 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2117.g84690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84691 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2117.g84691 ⟨trivial, trivial, a84690, trivial⟩

theorem a84692 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2117.g84692 ⟨trivial, a84691, trivial⟩

theorem a84693 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2117.g84693 ⟨trivial, a84692, trivial, trivial, trivial, trivial, trivial⟩

theorem a84694 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2117.g84694 ⟨a84693, trivial, trivial, trivial⟩

theorem a84695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2117.g84695 ⟨trivial, trivial, trivial, trivial⟩

theorem a84696 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2117.g84696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84697 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2117.g84697 ⟨trivial, a84696, trivial⟩

theorem a84698 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2117.g84698 ⟨trivial, a84697, trivial, trivial, trivial, a84695, trivial⟩

theorem a84699 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2117.g84699 ⟨a84698, a84694, trivial⟩

theorem a84700 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2117.g84700 ⟨trivial, trivial, trivial, trivial⟩

theorem a84701 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2117.g84701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a84700, trivial⟩

theorem a84702 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2117.g84702 ⟨a84701, trivial, trivial, trivial⟩

theorem a84703 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2117.g84703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84704 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2117.g84704 ⟨trivial, trivial, trivial, trivial, trivial, a84703, trivial⟩

theorem a84705 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2117.g84705 ⟨a84704, a84702, trivial⟩

theorem a84706 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2117.g84706 ⟨trivial, a84705, trivial⟩

theorem a84707 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2117.g84707 ⟨trivial, trivial, trivial, trivial⟩

theorem a84708 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2117.g84708 ⟨trivial, trivial, a84707, trivial⟩

theorem a84709 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2117.g84709 ⟨trivial, trivial, trivial⟩

theorem a84710 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2117.g84710 ⟨trivial, a84709, trivial, trivial, trivial⟩

theorem a84711 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2117.g84711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84712 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2117.g84712 ⟨trivial, a84711, trivial⟩

theorem a84713 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2117.g84713 ⟨trivial, a84712, a84710, trivial⟩

theorem a84714 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2117.g84714 ⟨trivial, a84713, trivial⟩

theorem a84715 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2117.g84715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84716 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2117.g84716 ⟨a84715, a84714, trivial, trivial, trivial, a84708, trivial⟩

theorem a84717 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2117.g84717 ⟨a84716, a84706, a84699, trivial⟩

theorem a84718 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2117.g84718 ⟨trivial, a84717, trivial⟩

theorem a84719 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2117.g84719 ⟨trivial, trivial, trivial, trivial⟩

theorem a84720 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2118.g84720 ⟨trivial, trivial, trivial, trivial⟩

theorem a84721 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2118.g84721 ⟨a84720, trivial⟩

theorem a84722 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2118.g84722 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84723 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84723 ⟨trivial, a84722, trivial⟩

theorem a84724 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2118.g84724 ⟨trivial, a84723, trivial, trivial⟩

theorem a84725 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2118.g84725 ⟨trivial, trivial, trivial, trivial⟩

theorem a84726 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2118.g84726 ⟨trivial, a84725, trivial, trivial, trivial⟩

theorem a84727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2118.g84727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84728 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84728 ⟨trivial, a84727, trivial⟩

theorem a84729 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2118.g84729 ⟨trivial, a84728, a84726, trivial⟩

theorem a84730 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84730 ⟨trivial, a84729, trivial⟩

theorem a84731 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2118.g84731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84732 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2118.g84732 ⟨a84731, a84730, trivial, a84724, trivial⟩

theorem a84733 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2118.g84733 ⟨a84732, trivial⟩

theorem a84734 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2118.g84734 ⟨trivial, a84733, a84721, trivial, trivial, a84719, trivial⟩

theorem a84735 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block2118.g84735 ⟨a84734, a84718, a84689, a84687, trivial, a84674, trivial⟩

theorem a84736 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2118.g84736 ⟨a84735, a84662, trivial, trivial⟩

theorem a84737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2118.g84737 ⟨a84736, trivial, trivial⟩

theorem a84738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2118.g84738 ⟨trivial, trivial, trivial, trivial⟩

theorem a84739 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84739 ⟨trivial, a84738, trivial⟩

theorem a84740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2118.g84740 ⟨trivial, trivial, a84739, trivial⟩

theorem a84741 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2118.g84741 ⟨trivial, trivial, trivial⟩

theorem a84742 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84742 ⟨trivial, a84741, trivial⟩

theorem a84743 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2118.g84743 ⟨trivial, a84742, trivial, trivial⟩

theorem a84744 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2118.g84744 ⟨trivial, trivial, trivial⟩

theorem a84745 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2118.g84745 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84746 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2118.g84746 ⟨trivial, trivial, a84745, trivial⟩

theorem a84747 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84747 ⟨trivial, a84746, trivial⟩

theorem a84748 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2118.g84748 ⟨trivial, a84747, trivial, trivial, trivial, trivial⟩

theorem a84749 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2118.g84749 ⟨a84748, a84744, trivial, trivial⟩

theorem a84750 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84750 ⟨trivial, a84749, trivial⟩

theorem a84751 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2118.g84751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84752 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2118.g84752 ⟨a84751, a84750, trivial⟩

theorem a84753 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84753 ⟨trivial, a84752, trivial⟩

theorem a84754 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2118.g84754 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84755 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2118.g84755 ⟨trivial, trivial, trivial, trivial⟩

theorem a84756 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2118.g84756 ⟨trivial, a84755, trivial⟩

theorem a84757 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 766 Block2118.g84757 ⟨trivial, a84756, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a84754, trivial⟩

theorem a84758 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2118.g84758 ⟨a84757, a84753, a84743, trivial, trivial, a84740, trivial⟩

theorem a84759 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2118.g84759 ⟨a84758, trivial, trivial⟩

theorem a84760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2119.g84760 ⟨trivial, trivial, trivial⟩

theorem a84761 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2119.g84761 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84762 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2119.g84762 ⟨trivial, a84761, trivial⟩

theorem a84763 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2119.g84763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a84762, trivial⟩

theorem a84764 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2119.g84764 ⟨a84763, trivial, trivial, trivial, trivial⟩

theorem a84765 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2119.g84765 ⟨a84764, a84760, trivial, trivial⟩

theorem a84766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2119.g84766 ⟨trivial, trivial, trivial, trivial⟩

theorem a84767 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2119.g84767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2119.g84768 ⟨a84767, trivial, trivial, trivial, a84766, trivial⟩

theorem a84769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2119.g84769 ⟨a84768, a84765, trivial⟩

theorem a84770 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2119.g84770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84771 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2119.g84771 ⟨a84770, trivial, trivial, trivial⟩

theorem a84772 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2119.g84772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84773 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2119.g84773 ⟨a84772, trivial, a84771, trivial⟩

theorem a84774 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2119.g84774 ⟨trivial, trivial, trivial⟩

theorem a84775 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2119.g84775 ⟨trivial, a84774, trivial⟩

theorem a84776 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2119.g84776 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84777 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2119.g84777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a84776, trivial⟩

theorem a84778 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2119.g84778 ⟨a84777, a84775, trivial, trivial, a84773, trivial⟩

theorem a84779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2119.g84779 ⟨a84778, a84769, trivial⟩

theorem a84780 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2119.g84780 ⟨trivial, a84779, trivial⟩

theorem a84781 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2119.g84781 ⟨trivial, trivial, trivial, trivial⟩

theorem a84782 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2119.g84782 ⟨trivial, a84781, trivial⟩

theorem a84783 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2119.g84783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84784 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2119.g84784 ⟨a84783, trivial, a84782, trivial⟩

theorem a84785 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2119.g84785 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84786 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2119.g84786 ⟨a84785, trivial, trivial, trivial⟩

theorem a84787 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2119.g84787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84788 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2119.g84788 ⟨a84787, a84786, trivial⟩

theorem a84789 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2119.g84789 ⟨trivial, trivial, trivial⟩

theorem a84790 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2119.g84790 ⟨trivial, a84789, trivial⟩

theorem a84791 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2119.g84791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84792 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2119.g84792 ⟨a84791, a84790, a84788, trivial⟩

theorem a84793 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2119.g84793 ⟨trivial, a84792, trivial⟩

theorem a84794 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2119.g84794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84795 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2119.g84795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84796 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2119.g84796 ⟨trivial, a84795, trivial⟩

theorem a84797 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2119.g84797 ⟨trivial, a84796, trivial, trivial, trivial, trivial, trivial, trivial, a84794, trivial⟩

theorem a84798 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2119.g84798 ⟨a84797, a84793, trivial, trivial, trivial, a84784, trivial⟩

theorem a84799 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2119.g84799 ⟨a84798, a84780, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
