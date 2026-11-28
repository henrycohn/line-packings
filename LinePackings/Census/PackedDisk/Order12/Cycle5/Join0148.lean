module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0592
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0593
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0594
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0595
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0147

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a23680 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0592.g23680 ⟨a23679, trivial⟩

theorem a23681 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 38 Block0592.g23681 ⟨trivial, a23680, a23673, trivial, trivial, a23669, trivial⟩

theorem a23682 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0592.g23682 ⟨a23681, a23668, a23653, trivial, a23649, trivial⟩

theorem a23683 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0592.g23683 ⟨a23682, a23644, trivial, trivial⟩

theorem a23684 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0592.g23684 ⟨a23683, a23615, trivial⟩

theorem a23685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0592.g23685 ⟨trivial, trivial, trivial⟩

theorem a23686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23686 ⟨trivial, a23685, trivial⟩

theorem a23687 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23687 ⟨trivial, a23686, trivial⟩

theorem a23688 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0592.g23688 ⟨trivial, trivial, trivial⟩

theorem a23689 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23689 ⟨trivial, a23688, trivial⟩

theorem a23690 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23690 ⟨trivial, a23689, trivial⟩

theorem a23691 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23691 ⟨trivial, a23690, trivial⟩

theorem a23692 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0592.g23692 ⟨trivial, trivial, trivial, trivial, a23691, trivial⟩

theorem a23693 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0592.g23693 ⟨a23692, a23687, trivial, trivial⟩

theorem a23694 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0592.g23694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23695 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23695 ⟨trivial, a23694, trivial⟩

theorem a23696 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23696 ⟨trivial, a23695, trivial⟩

theorem a23697 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23697 ⟨trivial, a23696, trivial⟩

theorem a23698 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23698 ⟨trivial, a23697, trivial⟩

theorem a23699 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0592.g23699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23700 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0592.g23700 ⟨a23699, a23698, trivial, trivial, trivial⟩

theorem a23701 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0592.g23701 ⟨a23700, a23693, trivial⟩

theorem a23702 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0592.g23702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23703 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0592.g23703 ⟨a23702, trivial, trivial, trivial, trivial⟩

theorem a23704 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0592.g23704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23705 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0592.g23705 ⟨a23704, trivial, a23703, trivial⟩

theorem a23706 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23706 ⟨trivial, a23705, trivial⟩

theorem a23707 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0592.g23707 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23708 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0592.g23708 ⟨a23707, a23706, trivial⟩

theorem a23709 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0592.g23709 ⟨trivial, trivial, trivial, trivial⟩

theorem a23710 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23710 ⟨trivial, a23709, trivial⟩

theorem a23711 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0592.g23711 ⟨trivial, trivial, trivial⟩

theorem a23712 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23712 ⟨trivial, a23711, trivial⟩

theorem a23713 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0592.g23713 ⟨trivial, a23712, trivial, trivial⟩

theorem a23714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0592.g23714 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0592.g23715 ⟨trivial, trivial, trivial, a23714, trivial⟩

theorem a23716 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0592.g23716 ⟨trivial, a23715, trivial⟩

theorem a23717 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0592.g23717 ⟨trivial, trivial, a23716, trivial⟩

theorem a23718 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0592.g23718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23719 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0592.g23719 ⟨trivial, trivial, a23718, trivial⟩

theorem a23720 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23720 ⟨trivial, a23719, trivial⟩

theorem a23721 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23721 ⟨trivial, a23720, trivial⟩

theorem a23722 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0593.g23722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23723 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0593.g23723 ⟨a23722, a23721, trivial, trivial, trivial, trivial, trivial, a23717, trivial⟩

theorem a23724 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0593.g23724 ⟨a23723, a23713, a23710, trivial, trivial, a23708, trivial⟩

theorem a23725 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0593.g23725 ⟨a23724, a23701, trivial, trivial⟩

theorem a23726 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0593.g23726 ⟨trivial, trivial, trivial, trivial⟩

theorem a23727 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0593.g23727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23728 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0593.g23728 ⟨a23727, a23726, trivial⟩

theorem a23729 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0593.g23729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23730 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0593.g23730 ⟨a23729, trivial, trivial, trivial⟩

theorem a23731 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0593.g23731 ⟨trivial, trivial, a23730, trivial⟩

theorem a23732 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23732 ⟨trivial, a23731, trivial⟩

theorem a23733 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23733 ⟨trivial, a23732, trivial⟩

theorem a23734 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23734 ⟨trivial, a23733, trivial⟩

theorem a23735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0593.g23735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23736 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23736 ⟨trivial, a23735, trivial⟩

theorem a23737 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0593.g23737 ⟨trivial, trivial, a23736, trivial⟩

theorem a23738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0593.g23738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23739 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23739 ⟨trivial, a23738, trivial⟩

theorem a23740 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0593.g23740 ⟨trivial, trivial, a23739, trivial⟩

theorem a23741 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23741 ⟨trivial, a23740, trivial⟩

theorem a23742 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0593.g23742 ⟨trivial, a23741, trivial, trivial, trivial, trivial, trivial, a23737, trivial⟩

theorem a23743 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0593.g23743 ⟨a23742, a23734, a23728, trivial, trivial⟩

theorem a23744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0593.g23744 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23745 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23745 ⟨trivial, a23744, trivial⟩

theorem a23746 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0593.g23746 ⟨trivial, a23745, trivial, trivial⟩

theorem a23747 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23747 ⟨trivial, a23746, trivial⟩

theorem a23748 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0593.g23748 ⟨trivial, trivial, trivial, trivial⟩

theorem a23749 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0593.g23749 ⟨trivial, trivial, trivial, trivial⟩

theorem a23750 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23750 ⟨trivial, a23749, trivial⟩

theorem a23751 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23751 ⟨trivial, a23750, trivial⟩

theorem a23752 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0593.g23752 ⟨trivial, a23751, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23753 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0593.g23753 ⟨a23752, a23748, trivial, trivial⟩

theorem a23754 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23754 ⟨trivial, a23753, trivial⟩

theorem a23755 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0593.g23755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23756 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23756 ⟨trivial, a23755, trivial⟩

theorem a23757 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0593.g23757 ⟨trivial, trivial, a23756, trivial⟩

theorem a23758 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0593.g23758 ⟨trivial, a23757, trivial⟩

theorem a23759 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0593.g23759 ⟨trivial, a23758, trivial, trivial, trivial, trivial⟩

theorem a23760 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0594.g23760 ⟨trivial, trivial, trivial⟩

theorem a23761 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0594.g23761 ⟨trivial, a23760, trivial⟩

theorem a23762 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0594.g23762 ⟨trivial, a23761, trivial⟩

theorem a23763 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0594.g23763 ⟨trivial, a23762, trivial, trivial, trivial⟩

theorem a23764 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0594.g23764 ⟨trivial, a23763, trivial⟩

theorem a23765 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0594.g23765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23766 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0594.g23766 ⟨a23765, a23764, trivial, trivial, trivial, trivial, trivial, trivial, a23759, trivial⟩

theorem a23767 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0594.g23767 ⟨a23766, a23754, a23747, trivial, trivial, a23743, trivial⟩

theorem a23768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0594.g23768 ⟨a23767, a23725, trivial⟩

theorem a23769 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0594.g23769 ⟨trivial, trivial, trivial⟩

theorem a23770 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0594.g23770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23771 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0594.g23771 ⟨a23770, trivial, trivial, trivial⟩

theorem a23772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0594.g23772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0594.g23773 ⟨trivial, trivial, trivial, a23772, trivial⟩

theorem a23774 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0594.g23774 ⟨a23773, a23771, trivial⟩

theorem a23775 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0594.g23775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23776 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0594.g23776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0594.g23777 ⟨a23776, trivial, a23775, trivial⟩

theorem a23778 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0594.g23778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23779 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0594.g23779 ⟨trivial, trivial, trivial, trivial, trivial, a23778, trivial⟩

theorem a23780 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0594.g23780 ⟨a23779, trivial, trivial, trivial, a23777, trivial⟩

theorem a23781 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0594.g23781 ⟨a23780, a23774, trivial⟩

theorem a23782 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0594.g23782 ⟨trivial, a23781, trivial⟩

theorem a23783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0594.g23783 ⟨trivial, trivial, trivial, trivial⟩

theorem a23784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0594.g23784 ⟨trivial, trivial, a23783, trivial⟩

theorem a23785 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0594.g23785 ⟨trivial, a23784, trivial⟩

theorem a23786 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0594.g23786 ⟨trivial, trivial, trivial, trivial⟩

theorem a23787 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0594.g23787 ⟨trivial, trivial, trivial, trivial, trivial, a23786, trivial⟩

theorem a23788 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0594.g23788 ⟨a23787, a23785, trivial⟩

theorem a23789 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0594.g23789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23790 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0594.g23790 ⟨trivial, a23789, trivial⟩

theorem a23791 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0594.g23791 ⟨trivial, trivial, trivial, trivial⟩

theorem a23792 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0594.g23792 ⟨trivial, trivial, trivial, trivial, trivial, a23791, trivial⟩

theorem a23793 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0594.g23793 ⟨a23792, trivial, a23790, trivial⟩

theorem a23794 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0594.g23794 ⟨trivial, a23793, trivial⟩

theorem a23795 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0594.g23795 ⟨trivial, trivial, trivial, trivial⟩

theorem a23796 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0594.g23796 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23797 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0594.g23797 ⟨trivial, a23796, trivial⟩

theorem a23798 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0594.g23798 ⟨trivial, a23797, trivial, trivial, trivial, trivial, a23795, trivial⟩

theorem a23799 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0594.g23799 ⟨a23798, a23794, trivial, trivial, trivial, trivial, a23788, trivial⟩

theorem a23800 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0595.g23800 ⟨a23799, a23782, a23769, trivial, trivial⟩

theorem a23801 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0595.g23801 ⟨trivial, trivial, trivial, trivial⟩

theorem a23802 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0595.g23802 ⟨trivial, trivial, trivial, trivial⟩

theorem a23803 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23803 ⟨trivial, a23802, trivial⟩

theorem a23804 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0595.g23804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23805 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0595.g23805 ⟨a23804, a23803, trivial⟩

theorem a23806 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23806 ⟨trivial, a23805, trivial⟩

theorem a23807 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0595.g23807 ⟨trivial, trivial, trivial, trivial⟩

theorem a23808 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0595.g23808 ⟨trivial, trivial, trivial, trivial⟩

theorem a23809 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23809 ⟨trivial, a23808, trivial⟩

theorem a23810 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0595.g23810 ⟨trivial, a23809, trivial, trivial, trivial, trivial, trivial, trivial, a23807, trivial⟩

theorem a23811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0595.g23811 ⟨a23810, a23806, a23801, trivial, trivial, trivial⟩

theorem a23812 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0595.g23812 ⟨trivial, trivial, trivial⟩

theorem a23813 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0595.g23813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23814 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0595.g23814 ⟨a23813, trivial, a23812, trivial⟩

theorem a23815 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23815 ⟨trivial, a23814, trivial⟩

theorem a23816 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0595.g23816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23817 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0595.g23817 ⟨a23816, a23815, trivial, trivial, trivial, trivial⟩

theorem a23818 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23818 ⟨trivial, a23817, trivial⟩

theorem a23819 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0595.g23819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23820 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0595.g23820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23821 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23821 ⟨trivial, a23820, trivial⟩

theorem a23822 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0595.g23822 ⟨trivial, a23821, trivial, trivial, trivial, trivial, trivial, a23819, trivial⟩

theorem a23823 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0595.g23823 ⟨a23822, a23818, trivial, trivial, trivial, a23811, trivial⟩

theorem a23824 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0595.g23824 ⟨a23823, a23800, trivial⟩

theorem a23825 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0595.g23825 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23826 ⟨trivial, a23825, trivial⟩

theorem a23827 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23827 ⟨trivial, a23826, trivial⟩

theorem a23828 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0595.g23828 ⟨a23827, a23824, trivial⟩

theorem a23829 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0595.g23829 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23830 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0595.g23830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23831 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0595.g23831 ⟨a23830, a23829, trivial⟩

theorem a23832 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0595.g23832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23833 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23833 ⟨trivial, a23832, trivial⟩

theorem a23834 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0595.g23834 ⟨trivial, a23833, trivial⟩

theorem a23835 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0595.g23835 ⟨trivial, a23834, a23831, trivial⟩

theorem a23836 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0595.g23836 ⟨a23835, a23828, trivial⟩

theorem a23837 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0595.g23837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23838 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0595.g23838 ⟨a23837, trivial, trivial, trivial, trivial⟩

theorem a23839 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0595.g23839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
