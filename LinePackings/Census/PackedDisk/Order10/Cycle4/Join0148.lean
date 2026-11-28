module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0592
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0593
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0594
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0595
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0147

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a23680 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0592.g23680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23681 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 4 Block0592.g23681 ⟨a23680, a23679, trivial, a23677, a23676, trivial⟩

theorem a23682 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0592.g23682 ⟨trivial, trivial, trivial⟩

theorem a23683 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0592.g23683 ⟨trivial, a23682, trivial, trivial⟩

theorem a23684 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0592.g23684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23685 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23685 ⟨trivial, a23684, trivial⟩

theorem a23686 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0592.g23686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23687 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0592.g23687 ⟨trivial, trivial, trivial, trivial, trivial, a23686, trivial⟩

theorem a23688 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0592.g23688 ⟨a23687, a23685, a23683, trivial, trivial, trivial, a23681, trivial⟩

theorem a23689 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0592.g23689 ⟨a23688, a23674, a23668, a23662, trivial, trivial, a23660, trivial⟩

theorem a23690 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0592.g23690 ⟨a23689, a23642, a23629, trivial, trivial⟩

theorem a23691 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0592.g23691 ⟨trivial, trivial, trivial, trivial⟩

theorem a23692 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0592.g23692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23693 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0592.g23693 ⟨a23692, a23691, trivial, trivial, trivial⟩

theorem a23694 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23694 ⟨trivial, a23693, trivial⟩

theorem a23695 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0592.g23695 ⟨a23694, a23690, trivial⟩

theorem a23696 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0592.g23696 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23697 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0592.g23697 ⟨trivial, trivial, trivial, a23696, trivial⟩

theorem a23698 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0592.g23698 ⟨trivial, trivial, trivial, trivial⟩

theorem a23699 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0592.g23699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23700 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0592.g23700 ⟨trivial, trivial, a23699, a23698, trivial⟩

theorem a23701 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0592.g23701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23702 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0592.g23702 ⟨trivial, trivial, a23701, trivial⟩

theorem a23703 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0592.g23703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23704 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0592.g23704 ⟨trivial, trivial, a23703, a23702, trivial⟩

theorem a23705 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0592.g23705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23706 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0592.g23706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23707 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0592.g23707 ⟨trivial, trivial, a23706, trivial⟩

theorem a23708 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23708 ⟨trivial, a23707, trivial⟩

theorem a23709 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0592.g23709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23710 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block0592.g23710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a23709, trivial⟩

theorem a23711 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0592.g23711 ⟨a23710, a23708, trivial, a23705, trivial, trivial, trivial, a23704, trivial⟩

theorem a23712 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0592.g23712 ⟨a23711, a23700, a23697, trivial, trivial⟩

theorem a23713 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0592.g23713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23714 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0592.g23714 ⟨trivial, trivial, a23713, trivial⟩

theorem a23715 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0592.g23715 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23716 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23716 ⟨trivial, a23715, trivial⟩

theorem a23717 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0592.g23717 ⟨trivial, a23716, a23714, trivial⟩

theorem a23718 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0592.g23718 ⟨trivial, trivial, trivial⟩

theorem a23719 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0592.g23719 ⟨trivial, a23718, trivial⟩

theorem a23720 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0593.g23720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23721 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0593.g23721 ⟨a23720, a23719, trivial, trivial, trivial⟩

theorem a23722 : GoodAt (mkPar 10 4) tab10 [2, 3, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23722 ⟨trivial, trivial, trivial, trivial⟩

theorem a23723 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0593.g23723 ⟨a23722, trivial, a23721, trivial⟩

theorem a23724 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0593.g23724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23725 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0593.g23725 ⟨trivial, trivial, trivial, a23724, trivial⟩

theorem a23726 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23726 ⟨trivial, trivial, trivial, trivial⟩

theorem a23727 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0593.g23727 ⟨trivial, trivial, a23726, trivial, trivial⟩

theorem a23728 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23728 ⟨trivial, trivial, trivial, trivial⟩

theorem a23729 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0593.g23729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23730 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0593.g23730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23731 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0593.g23731 ⟨trivial, trivial, trivial, trivial, trivial, a23730, trivial⟩

theorem a23732 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0593.g23732 ⟨a23731, a23729, a23728, trivial⟩

theorem a23733 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23733 ⟨trivial, a23732, trivial⟩

theorem a23734 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23734 ⟨trivial, trivial, trivial, trivial⟩

theorem a23735 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23735 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23736 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0593.g23736 ⟨trivial, trivial, a23735, a23734, trivial⟩

theorem a23737 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0593.g23737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23738 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23738 ⟨trivial, a23737, trivial⟩

theorem a23739 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0593.g23739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23740 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0593.g23740 ⟨a23739, a23738, trivial, trivial, trivial, trivial, trivial, a23736, trivial⟩

theorem a23741 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0593.g23741 ⟨a23740, a23733, a23727, a23725, trivial, trivial⟩

theorem a23742 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23742 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23743 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23743 ⟨trivial, a23742, trivial⟩

theorem a23744 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0593.g23744 ⟨a23743, a23741, trivial⟩

theorem a23745 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23745 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23746 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23746 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23747 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23747 ⟨trivial, trivial, trivial, trivial⟩

theorem a23748 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23748 ⟨trivial, a23747, trivial⟩

theorem a23749 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0593.g23749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23750 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0593.g23750 ⟨a23749, a23748, a23746, a23745, trivial, trivial⟩

theorem a23751 : GoodAt (mkPar 10 4) tab10 [2, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23751 ⟨trivial, trivial, trivial, trivial⟩

theorem a23752 : GoodAt (mkPar 10 4) tab10 [3, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0593.g23752 ⟨trivial, trivial, trivial, trivial⟩

theorem a23753 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0593.g23753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23754 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23754 ⟨trivial, a23753, trivial⟩

theorem a23755 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0593.g23755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23756 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block0593.g23756 ⟨a23755, a23754, trivial, trivial, trivial, trivial, trivial⟩

theorem a23757 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0593.g23757 ⟨trivial, a23756, trivial⟩

theorem a23758 : GoodAt (mkPar 10 4) tab10 [5, 5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0593.g23758 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23759 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0593.g23759 ⟨a23758, a23757, a23752, a23751, trivial, a23750, trivial⟩

theorem a23760 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0594.g23760 ⟨a23759, a23744, a23723, a23717, trivial, a23712, trivial⟩

theorem a23761 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0594.g23761 ⟨a23760, a23695, a23622, trivial, trivial⟩

theorem a23762 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0594.g23762 ⟨trivial, trivial, trivial⟩

theorem a23763 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23763 ⟨trivial, a23762, trivial⟩

theorem a23764 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0594.g23764 ⟨trivial, trivial, trivial, trivial⟩

theorem a23765 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0594.g23765 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23766 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0594.g23766 ⟨a23765, trivial, trivial, trivial, a23764, trivial⟩

theorem a23767 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0594.g23767 ⟨a23766, trivial, trivial, trivial⟩

theorem a23768 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23768 ⟨trivial, a23767, trivial⟩

theorem a23769 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0594.g23769 ⟨trivial, trivial, trivial⟩

theorem a23770 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23771 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0594.g23771 ⟨trivial, trivial, trivial, trivial⟩

theorem a23772 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0594.g23772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a23771, trivial⟩

theorem a23773 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block0594.g23773 ⟨a23772, trivial, a23770, a23769, trivial⟩

theorem a23774 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23775 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23775 ⟨trivial, a23774, trivial⟩

theorem a23776 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0594.g23776 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23777 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0594.g23777 ⟨trivial, trivial, trivial, trivial, trivial, a23776, trivial⟩

theorem a23778 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0594.g23778 ⟨a23777, a23775, trivial, trivial, trivial, a23773, trivial⟩

theorem a23779 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0594.g23779 ⟨a23778, a23768, a23763, trivial, trivial⟩

theorem a23780 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23781 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23781 ⟨trivial, a23780, trivial⟩

theorem a23782 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0594.g23782 ⟨a23781, a23779, trivial⟩

theorem a23783 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23784 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23784 ⟨trivial, a23783, trivial⟩

theorem a23785 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0594.g23785 ⟨trivial, a23784, trivial, trivial⟩

theorem a23786 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0594.g23786 ⟨a23785, a23782, trivial⟩

theorem a23787 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0594.g23787 ⟨trivial, trivial, trivial, trivial⟩

theorem a23788 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0594.g23788 ⟨trivial, trivial, a23787, trivial⟩

theorem a23789 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0594.g23789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23790 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0594.g23790 ⟨a23789, a23788, trivial⟩

theorem a23791 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0594.g23791 ⟨trivial, trivial, trivial, trivial⟩

theorem a23792 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0594.g23792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23793 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0594.g23793 ⟨a23792, trivial, trivial, trivial, a23791, trivial⟩

theorem a23794 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0594.g23794 ⟨a23793, trivial, trivial, trivial⟩

theorem a23795 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0594.g23795 ⟨trivial, trivial, trivial, trivial⟩

theorem a23796 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0594.g23796 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23797 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0594.g23797 ⟨a23796, trivial, trivial, trivial, a23795, trivial⟩

theorem a23798 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0594.g23798 ⟨a23797, trivial, trivial, trivial⟩

theorem a23799 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0594.g23799 ⟨trivial, a23798, trivial⟩

theorem a23800 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23800 ⟨trivial, trivial, trivial, trivial⟩

theorem a23801 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0595.g23801 ⟨a23800, a23799, a23794, trivial⟩

theorem a23802 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0595.g23802 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23803 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0595.g23803 ⟨trivial, trivial, trivial, a23802, trivial⟩

theorem a23804 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0595.g23804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23805 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0595.g23805 ⟨a23804, a23803, trivial⟩

theorem a23806 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0595.g23806 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23807 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23807 ⟨trivial, a23806, trivial⟩

theorem a23808 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23808 ⟨trivial, a23807, trivial⟩

theorem a23809 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0595.g23809 ⟨trivial, trivial, trivial, a23808, trivial⟩

theorem a23810 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0595.g23810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23811 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0595.g23811 ⟨trivial, trivial, a23810, trivial⟩

theorem a23812 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23812 ⟨trivial, trivial, trivial, trivial⟩

theorem a23813 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23813 ⟨trivial, a23812, trivial⟩

theorem a23814 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0595.g23814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23815 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0595.g23815 ⟨a23814, a23813, trivial, trivial, trivial, trivial, a23811, trivial⟩

theorem a23816 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block0595.g23816 ⟨a23815, trivial, a23809, a23805, trivial⟩

theorem a23817 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0595.g23817 ⟨trivial, trivial, trivial⟩

theorem a23818 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0595.g23818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23819 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0595.g23819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23820 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0595.g23820 ⟨a23819, trivial, trivial, trivial, trivial⟩

theorem a23821 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23821 ⟨trivial, a23820, trivial⟩

theorem a23822 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0595.g23822 ⟨trivial, a23821, a23818, trivial⟩

theorem a23823 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0595.g23823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23824 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0595.g23824 ⟨a23823, trivial, trivial, trivial⟩

theorem a23825 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0595.g23825 ⟨a23824, trivial⟩

theorem a23826 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0595.g23826 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23827 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0595.g23827 ⟨trivial, trivial, a23826, trivial⟩

theorem a23828 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0595.g23828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23829 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23829 ⟨trivial, trivial, trivial, trivial⟩

theorem a23830 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0595.g23830 ⟨trivial, a23829, trivial⟩

theorem a23831 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 20 Block0595.g23831 ⟨trivial, a23830, trivial, a23828, a23827, trivial⟩

theorem a23832 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0595.g23832 ⟨trivial, trivial, trivial, trivial⟩

theorem a23833 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0595.g23833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23834 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0595.g23834 ⟨a23833, trivial⟩

theorem a23835 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0595.g23835 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23836 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0595.g23836 ⟨trivial, trivial, trivial, trivial, trivial, a23835, trivial⟩

theorem a23837 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0595.g23837 ⟨a23836, a23834, a23832, trivial, trivial, trivial, a23831, trivial⟩

theorem a23838 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0595.g23838 ⟨a23837, a23825, a23822, a23817, trivial, trivial, a23816, trivial⟩

theorem a23839 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0595.g23839 ⟨a23838, a23801, a23790, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
