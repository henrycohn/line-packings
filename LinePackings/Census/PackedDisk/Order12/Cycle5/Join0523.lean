module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2092
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2093
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2094
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2095
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0522

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a83680 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2092.g83680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83681 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2092.g83681 ⟨a83680, trivial, trivial⟩

theorem a83682 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83682 ⟨trivial, a83681, trivial⟩

theorem a83683 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2092.g83683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83684 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2092.g83684 ⟨a83683, a83682, trivial, trivial, trivial⟩

theorem a83685 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2092.g83685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83686 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2092.g83686 ⟨a83685, trivial, trivial, trivial⟩

theorem a83687 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83687 ⟨trivial, a83686, trivial⟩

theorem a83688 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2092.g83688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83689 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2092.g83689 ⟨a83688, a83687, trivial, trivial, trivial⟩

theorem a83690 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83690 ⟨trivial, a83689, trivial⟩

theorem a83691 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2092.g83691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2092.g83692 ⟨a83691, a83690, trivial, trivial, a83684, trivial⟩

theorem a83693 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2092.g83693 ⟨a83692, a83679, trivial⟩

theorem a83694 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2092.g83694 ⟨trivial, trivial, trivial, trivial⟩

theorem a83695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83695 ⟨trivial, a83694, trivial⟩

theorem a83696 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83696 ⟨trivial, a83695, trivial⟩

theorem a83697 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2092.g83697 ⟨a83696, a83693, trivial⟩

theorem a83698 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2092.g83698 ⟨trivial, trivial, trivial, trivial⟩

theorem a83699 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83699 ⟨trivial, a83698, trivial⟩

theorem a83700 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2092.g83700 ⟨trivial, trivial, trivial, trivial⟩

theorem a83701 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83701 ⟨trivial, a83700, trivial⟩

theorem a83702 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83702 ⟨trivial, a83701, trivial⟩

theorem a83703 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2092.g83703 ⟨trivial, a83702, a83699, trivial⟩

theorem a83704 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2092.g83704 ⟨a83703, a83697, trivial⟩

theorem a83705 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2092.g83705 ⟨trivial, trivial, trivial, trivial⟩

theorem a83706 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2092.g83706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2092.g83707 ⟨a83706, a83705, trivial⟩

theorem a83708 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2092.g83708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83709 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2092.g83709 ⟨a83708, trivial, trivial, trivial⟩

theorem a83710 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2092.g83710 ⟨a83709, a83707, trivial⟩

theorem a83711 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2092.g83711 ⟨trivial, trivial, trivial⟩

theorem a83712 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2092.g83712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83713 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2092.g83713 ⟨a83712, trivial, trivial, a83711, trivial⟩

theorem a83714 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2092.g83714 ⟨a83713, a83710, trivial⟩

theorem a83715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2092.g83715 ⟨trivial, trivial, trivial⟩

theorem a83716 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83716 ⟨trivial, a83715, trivial⟩

theorem a83717 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2092.g83717 ⟨trivial, trivial, trivial⟩

theorem a83718 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2092.g83718 ⟨trivial, a83717, trivial⟩

theorem a83719 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2092.g83719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2093.g83720 ⟨a83719, a83718, a83716, trivial⟩

theorem a83721 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2093.g83721 ⟨trivial, trivial, trivial⟩

theorem a83722 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83722 ⟨trivial, a83721, trivial⟩

theorem a83723 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2093.g83723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83724 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2093.g83724 ⟨trivial, trivial, trivial, trivial⟩

theorem a83725 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83725 ⟨trivial, a83724, trivial⟩

theorem a83726 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83726 ⟨trivial, a83725, trivial⟩

theorem a83727 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block2093.g83727 ⟨trivial, trivial, a83726, trivial, trivial, trivial, trivial, a83723, trivial⟩

theorem a83728 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2093.g83728 ⟨a83727, a83722, trivial, trivial, a83720, trivial⟩

theorem a83729 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2093.g83729 ⟨a83728, a83714, trivial⟩

theorem a83730 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83730 ⟨trivial, a83729, trivial⟩

theorem a83731 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2093.g83731 ⟨trivial, trivial, trivial, trivial⟩

theorem a83732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83732 ⟨trivial, a83731, trivial⟩

theorem a83733 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83733 ⟨trivial, a83732, trivial⟩

theorem a83734 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83734 ⟨trivial, a83733, trivial⟩

theorem a83735 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2093.g83735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83736 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2093.g83736 ⟨a83735, a83734, trivial⟩

theorem a83737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2093.g83737 ⟨trivial, trivial, trivial⟩

theorem a83738 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83738 ⟨trivial, a83737, trivial⟩

theorem a83739 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2093.g83739 ⟨trivial, trivial, trivial⟩

theorem a83740 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83740 ⟨trivial, a83739, trivial⟩

theorem a83741 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2093.g83741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83742 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2093.g83742 ⟨a83741, a83740, a83738, trivial⟩

theorem a83743 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83743 ⟨trivial, a83742, trivial⟩

theorem a83744 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2093.g83744 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83745 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83745 ⟨trivial, a83744, trivial⟩

theorem a83746 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2093.g83746 ⟨trivial, a83745, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83747 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2093.g83747 ⟨a83746, a83743, trivial, trivial, trivial, a83736, trivial⟩

theorem a83748 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2093.g83748 ⟨a83747, a83730, trivial, trivial⟩

theorem a83749 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2093.g83749 ⟨trivial, trivial, trivial⟩

theorem a83750 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2093.g83750 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83751 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2093.g83751 ⟨a83750, a83749, trivial⟩

theorem a83752 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2093.g83752 ⟨trivial, trivial, trivial, trivial⟩

theorem a83753 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2093.g83753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83754 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2093.g83754 ⟨a83753, trivial, trivial, trivial, a83752, trivial⟩

theorem a83755 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2093.g83755 ⟨a83754, a83751, trivial⟩

theorem a83756 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83756 ⟨trivial, a83755, trivial⟩

theorem a83757 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2093.g83757 ⟨trivial, trivial, trivial, trivial⟩

theorem a83758 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2093.g83758 ⟨trivial, a83757, trivial⟩

theorem a83759 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2093.g83759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83760 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2094.g83760 ⟨a83759, a83758, trivial, trivial, trivial, trivial, trivial⟩

theorem a83761 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2094.g83761 ⟨a83760, a83756, trivial, trivial⟩

theorem a83762 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83762 ⟨trivial, a83761, trivial⟩

theorem a83763 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2094.g83763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83764 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2094.g83764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83765 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2094.g83765 ⟨a83764, trivial, trivial⟩

theorem a83766 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83766 ⟨trivial, a83765, trivial⟩

theorem a83767 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2094.g83767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83768 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2094.g83768 ⟨a83767, a83766, a83763, trivial, trivial⟩

theorem a83769 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2094.g83769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83770 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2094.g83770 ⟨a83769, trivial, trivial, trivial⟩

theorem a83771 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83771 ⟨trivial, a83770, trivial⟩

theorem a83772 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2094.g83772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83773 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2094.g83773 ⟨a83772, a83771, trivial, trivial, trivial⟩

theorem a83774 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83774 ⟨trivial, a83773, trivial⟩

theorem a83775 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2094.g83775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83776 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2094.g83776 ⟨a83775, a83774, trivial, trivial, trivial, a83768, trivial⟩

theorem a83777 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2094.g83777 ⟨a83776, a83762, a83748, trivial⟩

theorem a83778 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2094.g83778 ⟨trivial, trivial, trivial, trivial⟩

theorem a83779 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2094.g83779 ⟨trivial, trivial, a83778, trivial⟩

theorem a83780 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83780 ⟨trivial, a83779, trivial⟩

theorem a83781 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2094.g83781 ⟨a83780, a83777, trivial⟩

theorem a83782 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2094.g83782 ⟨trivial, trivial, trivial⟩

theorem a83783 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2094.g83783 ⟨trivial, trivial, a83782, trivial⟩

theorem a83784 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2094.g83784 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83785 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2094.g83785 ⟨a83784, trivial, trivial, trivial, trivial⟩

theorem a83786 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2094.g83786 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83787 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2094.g83787 ⟨a83786, a83785, trivial⟩

theorem a83788 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83788 ⟨trivial, a83787, trivial⟩

theorem a83789 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83789 ⟨trivial, a83788, trivial⟩

theorem a83790 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2094.g83790 ⟨trivial, trivial, trivial, trivial⟩

theorem a83791 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2094.g83791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83792 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2094.g83792 ⟨a83791, trivial, trivial, trivial, trivial, a83790, trivial⟩

theorem a83793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2094.g83793 ⟨a83792, a83789, trivial⟩

theorem a83794 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83794 ⟨trivial, a83793, trivial⟩

theorem a83795 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2094.g83795 ⟨trivial, trivial, trivial⟩

theorem a83796 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2094.g83796 ⟨trivial, trivial, trivial, trivial⟩

theorem a83797 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2094.g83797 ⟨trivial, a83796, trivial⟩

theorem a83798 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2094.g83798 ⟨trivial, a83797, trivial, trivial, trivial, trivial, a83795, trivial⟩

theorem a83799 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2094.g83799 ⟨a83798, a83794, a83783, trivial, trivial⟩

theorem a83800 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2095.g83800 ⟨trivial, trivial, trivial⟩

theorem a83801 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83801 ⟨trivial, a83800, trivial⟩

theorem a83802 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83802 ⟨trivial, a83801, trivial⟩

theorem a83803 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2095.g83803 ⟨trivial, a83802, trivial, trivial⟩

theorem a83804 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2095.g83804 ⟨trivial, trivial, trivial⟩

theorem a83805 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83805 ⟨trivial, a83804, trivial⟩

theorem a83806 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2095.g83806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2095.g83807 ⟨a83806, a83805, trivial⟩

theorem a83808 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83808 ⟨trivial, a83807, trivial⟩

theorem a83809 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2095.g83809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83810 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2095.g83810 ⟨a83809, a83808, a83803, trivial, trivial⟩

theorem a83811 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83811 ⟨trivial, a83810, trivial⟩

theorem a83812 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2095.g83812 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83813 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2095.g83813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83814 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83814 ⟨trivial, a83813, trivial⟩

theorem a83815 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2095.g83815 ⟨trivial, a83814, trivial, trivial, trivial, trivial, trivial, a83812, trivial⟩

theorem a83816 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2095.g83816 ⟨a83815, a83811, trivial, trivial, a83799, trivial⟩

theorem a83817 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2095.g83817 ⟨trivial, trivial, trivial, trivial⟩

theorem a83818 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2095.g83818 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83819 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2095.g83819 ⟨a83818, trivial, trivial⟩

theorem a83820 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2095.g83820 ⟨trivial, trivial, trivial⟩

theorem a83821 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2095.g83821 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83822 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2095.g83822 ⟨a83821, trivial, trivial⟩

theorem a83823 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83823 ⟨trivial, a83822, trivial⟩

theorem a83824 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2095.g83824 ⟨trivial, a83823, a83820, trivial⟩

theorem a83825 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2095.g83825 ⟨trivial, trivial, trivial, trivial⟩

theorem a83826 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2095.g83826 ⟨trivial, trivial, trivial, trivial⟩

theorem a83827 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2095.g83827 ⟨trivial, trivial, a83826, trivial, trivial, trivial, a83825, trivial⟩

theorem a83828 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2095.g83828 ⟨a83827, a83824, a83819, trivial⟩

theorem a83829 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83829 ⟨trivial, a83828, trivial⟩

theorem a83830 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2095.g83830 ⟨trivial, trivial, trivial, trivial⟩

theorem a83831 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2095.g83831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83832 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83832 ⟨trivial, a83831, trivial⟩

theorem a83833 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2095.g83833 ⟨trivial, a83832, trivial, trivial, trivial, trivial, a83830, trivial⟩

theorem a83834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2095.g83834 ⟨a83833, a83829, a83817, trivial, trivial⟩

theorem a83835 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2095.g83835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83836 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2095.g83836 ⟨a83835, trivial, trivial, trivial⟩

theorem a83837 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83837 ⟨trivial, a83836, trivial⟩

theorem a83838 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2095.g83838 ⟨trivial, a83837, trivial⟩

theorem a83839 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2095.g83839 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
