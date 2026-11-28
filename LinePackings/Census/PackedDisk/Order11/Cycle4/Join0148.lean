module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0592
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0593
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0594
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0595
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0147

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a23680 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0592.g23680 ⟨a23679, a23678, trivial, trivial, trivial, trivial⟩

theorem a23681 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0592.g23681 ⟨a23680, trivial, a23672, trivial⟩

theorem a23682 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0592.g23682 ⟨trivial, trivial, trivial⟩

theorem a23683 : GoodAt (mkPar 11 4) tab11 [1, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0592.g23683 ⟨trivial, trivial, a23682, trivial⟩

theorem a23684 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0592.g23684 ⟨trivial, trivial, trivial, trivial⟩

theorem a23685 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23685 ⟨trivial, a23684, trivial⟩

theorem a23686 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23686 ⟨trivial, a23685, trivial⟩

theorem a23687 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0592.g23687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23688 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0592.g23688 ⟨a23687, a23686, trivial, trivial, trivial, trivial⟩

theorem a23689 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0592.g23689 ⟨a23688, trivial⟩

theorem a23690 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0592.g23690 ⟨trivial, trivial, trivial, trivial⟩

theorem a23691 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0592.g23691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23692 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0592.g23692 ⟨a23691, trivial, a23690, trivial, trivial⟩

theorem a23693 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0592.g23693 ⟨a23692, a23689, trivial⟩

theorem a23694 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0592.g23694 ⟨trivial, trivial, trivial⟩

theorem a23695 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23695 ⟨trivial, a23694, trivial⟩

theorem a23696 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0592.g23696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23697 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0592.g23697 ⟨a23696, trivial, trivial⟩

theorem a23698 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23698 ⟨trivial, a23697, trivial⟩

theorem a23699 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23699 ⟨trivial, a23698, trivial⟩

theorem a23700 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0592.g23700 ⟨trivial, a23699, a23695, trivial⟩

theorem a23701 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0592.g23701 ⟨trivial, trivial, trivial⟩

theorem a23702 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23702 ⟨trivial, a23701, trivial⟩

theorem a23703 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0592.g23703 ⟨trivial, trivial, trivial, trivial⟩

theorem a23704 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23704 ⟨trivial, a23703, trivial⟩

theorem a23705 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0592.g23705 ⟨trivial, a23704, trivial, trivial⟩

theorem a23706 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0592.g23706 ⟨trivial, trivial, trivial, trivial⟩

theorem a23707 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23707 ⟨trivial, a23706, trivial⟩

theorem a23708 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 38 Block0592.g23708 ⟨trivial, a23707, a23705, trivial, trivial, a23702, trivial⟩

theorem a23709 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0592.g23709 ⟨a23708, a23700, a23693, trivial⟩

theorem a23710 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23710 ⟨trivial, a23709, trivial⟩

theorem a23711 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0592.g23711 ⟨trivial, trivial, trivial, trivial⟩

theorem a23712 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 3, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0592.g23712 ⟨trivial, trivial, trivial⟩

theorem a23713 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23713 ⟨trivial, a23712, trivial⟩

theorem a23714 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23714 ⟨trivial, a23713, trivial⟩

theorem a23715 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0592.g23715 ⟨trivial, a23714, trivial, trivial, trivial⟩

theorem a23716 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23716 ⟨trivial, a23715, trivial⟩

theorem a23717 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0592.g23717 ⟨trivial, a23716, trivial, trivial, trivial, trivial, trivial, a23711, trivial⟩

theorem a23718 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0592.g23718 ⟨a23717, a23710, a23683, a23681, trivial⟩

theorem a23719 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0592.g23719 ⟨trivial, trivial, trivial, trivial⟩

theorem a23720 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0593.g23720 ⟨trivial, trivial, a23719, trivial⟩

theorem a23721 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0593.g23721 ⟨a23720, trivial⟩

theorem a23722 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23722 ⟨trivial, trivial, trivial, trivial⟩

theorem a23723 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0593.g23723 ⟨trivial, trivial, a23722, trivial⟩

theorem a23724 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0593.g23724 ⟨a23723, trivial⟩

theorem a23725 : GoodAt (mkPar 11 4) tab11 [0, 3, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0593.g23725 ⟨trivial, a23724, a23721, trivial⟩

theorem a23726 : GoodAt (mkPar 11 4) tab11 [3, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0593.g23726 ⟨trivial, trivial, a23725, trivial⟩

theorem a23727 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23727 ⟨trivial, trivial, trivial, trivial⟩

theorem a23728 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23728 ⟨trivial, a23727, trivial⟩

theorem a23729 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23729 ⟨trivial, a23728, trivial⟩

theorem a23730 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0593.g23730 ⟨trivial, a23729, trivial, trivial, trivial⟩

theorem a23731 : GoodAt (mkPar 11 4) tab11 [0, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0593.g23731 ⟨trivial, trivial, a23730, trivial⟩

theorem a23732 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23732 ⟨trivial, trivial, trivial, trivial⟩

theorem a23733 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0593.g23733 ⟨a23732, trivial⟩

theorem a23734 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23734 ⟨trivial, a23733, trivial⟩

theorem a23735 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0593.g23735 ⟨trivial, a23734, trivial, trivial, trivial⟩

theorem a23736 : GoodAt (mkPar 11 4) tab11 [1, 4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23736 ⟨trivial, a23735, trivial⟩

theorem a23737 : GoodAt (mkPar 11 4) tab11 [4, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0593.g23737 ⟨trivial, a23736, a23731, trivial⟩

theorem a23738 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0593.g23738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23739 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0593.g23739 ⟨a23738, trivial, trivial⟩

theorem a23740 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0593.g23740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23741 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23741 ⟨trivial, a23740, trivial⟩

theorem a23742 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0593.g23742 ⟨trivial, a23741, trivial, trivial, trivial, trivial⟩

theorem a23743 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0593.g23743 ⟨a23742, trivial, a23739, trivial⟩

theorem a23744 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23744 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23745 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0593.g23745 ⟨a23744, trivial, trivial, trivial⟩

theorem a23746 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23746 ⟨trivial, trivial, trivial, trivial⟩

theorem a23747 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0593.g23747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23748 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0593.g23748 ⟨a23747, a23746, a23745, trivial⟩

theorem a23749 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23749 ⟨trivial, a23748, trivial⟩

theorem a23750 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23750 ⟨trivial, trivial, trivial, trivial⟩

theorem a23751 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0593.g23751 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23752 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23752 ⟨trivial, a23751, trivial⟩

theorem a23753 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0593.g23753 ⟨trivial, a23752, trivial, trivial, trivial, trivial, a23750, trivial⟩

theorem a23754 : GoodAt (mkPar 11 4) tab11 [0, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0593.g23754 ⟨a23753, a23749, trivial, trivial, a23743, trivial⟩

theorem a23755 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23756 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0593.g23756 ⟨a23755, trivial⟩

theorem a23757 : GoodAt (mkPar 11 4) tab11 [1, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0593.g23757 ⟨a23756, trivial⟩

theorem a23758 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23758 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23759 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23759 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23760 : GoodAt (mkPar 11 4) tab11 [1, 2, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0594.g23760 ⟨a23759, trivial⟩

theorem a23761 : GoodAt (mkPar 11 4) tab11 [2, 5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0594.g23761 ⟨trivial, a23760, a23758, trivial⟩

theorem a23762 : GoodAt (mkPar 11 4) tab11 [5, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0594.g23762 ⟨a23761, a23757, a23754, trivial⟩

theorem a23763 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0594.g23763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23764 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0594.g23764 ⟨trivial, trivial, a23763, trivial⟩

theorem a23765 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23765 ⟨trivial, a23764, trivial⟩

theorem a23766 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0594.g23766 ⟨trivial, a23765, trivial, trivial, trivial⟩

theorem a23767 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0594.g23767 ⟨a23766, trivial, trivial⟩

theorem a23768 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0594.g23768 ⟨trivial, trivial, trivial⟩

theorem a23769 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0594.g23769 ⟨trivial, trivial, trivial, trivial⟩

theorem a23770 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0594.g23770 ⟨trivial, trivial, trivial, trivial⟩

theorem a23771 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0594.g23771 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23772 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0594.g23772 ⟨trivial, trivial, a23771, trivial⟩

theorem a23773 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23773 ⟨trivial, a23772, trivial⟩

theorem a23774 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0594.g23774 ⟨trivial, a23773, trivial, a23770, trivial⟩

theorem a23775 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23775 ⟨trivial, a23774, trivial⟩

theorem a23776 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0594.g23776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23777 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0594.g23777 ⟨a23776, a23775, a23769, trivial, trivial, trivial⟩

theorem a23778 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0594.g23778 ⟨a23777, a23768, a23767, trivial⟩

theorem a23779 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23779 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23780 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0594.g23780 ⟨trivial, trivial, trivial⟩

theorem a23781 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0594.g23781 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23782 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0594.g23782 ⟨a23781, a23780, trivial⟩

theorem a23783 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0594.g23783 ⟨trivial, trivial, a23782, trivial⟩

theorem a23784 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23785 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0594.g23785 ⟨trivial, trivial, trivial⟩

theorem a23786 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23786 ⟨trivial, a23785, trivial⟩

theorem a23787 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0594.g23787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23788 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0594.g23788 ⟨a23787, a23786, a23784, trivial, trivial, trivial⟩

theorem a23789 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0594.g23789 ⟨a23788, trivial, trivial⟩

theorem a23790 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23790 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23791 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0594.g23791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23792 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0594.g23792 ⟨a23791, a23790, trivial⟩

theorem a23793 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23793 ⟨trivial, a23792, trivial⟩

theorem a23794 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23794 ⟨trivial, a23793, trivial⟩

theorem a23795 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23796 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23796 ⟨trivial, a23795, trivial⟩

theorem a23797 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0594.g23797 ⟨trivial, a23796, trivial, trivial⟩

theorem a23798 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0594.g23798 ⟨trivial, trivial, trivial, trivial⟩

theorem a23799 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23799 ⟨trivial, a23798, trivial⟩

theorem a23800 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0595.g23800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23801 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0595.g23801 ⟨a23800, a23799, a23797, trivial, trivial, trivial⟩

theorem a23802 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0595.g23802 ⟨a23801, a23794, a23789, trivial⟩

theorem a23803 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0595.g23803 ⟨trivial, trivial, trivial⟩

theorem a23804 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0595.g23804 ⟨trivial, trivial, trivial⟩

theorem a23805 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23805 ⟨trivial, a23804, trivial⟩

theorem a23806 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0595.g23806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23807 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0595.g23807 ⟨a23806, a23805, trivial, trivial⟩

theorem a23808 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0595.g23808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23809 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0595.g23809 ⟨a23808, trivial, trivial⟩

theorem a23810 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23810 ⟨trivial, a23809, trivial⟩

theorem a23811 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0595.g23811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23812 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23812 ⟨trivial, a23811, trivial⟩

theorem a23813 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0595.g23813 ⟨trivial, a23812, trivial, trivial, trivial, trivial⟩

theorem a23814 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0595.g23814 ⟨a23813, a23810, a23807, trivial⟩

theorem a23815 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23815 ⟨trivial, a23814, trivial⟩

theorem a23816 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0595.g23816 ⟨trivial, a23815, a23803, trivial⟩

theorem a23817 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23817 ⟨trivial, trivial, trivial, trivial⟩

theorem a23818 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0595.g23818 ⟨trivial, trivial, a23817, trivial⟩

theorem a23819 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23819 ⟨trivial, trivial, trivial, trivial⟩

theorem a23820 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23820 ⟨trivial, a23819, trivial⟩

theorem a23821 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0595.g23821 ⟨trivial, a23820, trivial, trivial, trivial⟩

theorem a23822 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23822 ⟨trivial, a23821, trivial⟩

theorem a23823 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0595.g23823 ⟨trivial, a23822, trivial, trivial⟩

theorem a23824 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23824 ⟨trivial, trivial, trivial, trivial⟩

theorem a23825 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23825 ⟨trivial, trivial, trivial, trivial⟩

theorem a23826 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23826 ⟨trivial, a23825, trivial⟩

theorem a23827 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0595.g23827 ⟨trivial, a23826, trivial, a23824, trivial⟩

theorem a23828 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23828 ⟨trivial, a23827, trivial⟩

theorem a23829 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0595.g23829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23830 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0595.g23830 ⟨a23829, a23828, a23823, trivial, trivial, a23818, trivial⟩

theorem a23831 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0595.g23831 ⟨a23830, a23816, a23802, trivial⟩

theorem a23832 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23832 ⟨trivial, trivial, trivial, trivial⟩

theorem a23833 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23833 ⟨trivial, a23832, trivial⟩

theorem a23834 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0595.g23834 ⟨a23833, a23831, trivial⟩

theorem a23835 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23835 ⟨trivial, trivial, trivial, trivial⟩

theorem a23836 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0595.g23836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23837 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0595.g23837 ⟨trivial, trivial, a23836, trivial, trivial⟩

theorem a23838 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0595.g23838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23839 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 7, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0595.g23839 ⟨a23838, a23837, a23835, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
