module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2168
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2169
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2170
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2171
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0541

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a86720 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86720 ⟨trivial, a86719, trivial⟩

theorem a86721 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86721 ⟨trivial, a86720, trivial⟩

theorem a86722 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2168.g86722 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86723 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2168.g86723 ⟨a86722, a86721, trivial⟩

theorem a86724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2168.g86724 ⟨trivial, trivial, trivial⟩

theorem a86725 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2168.g86725 ⟨a86724, trivial⟩

theorem a86726 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86726 ⟨trivial, a86725, trivial⟩

theorem a86727 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86727 ⟨trivial, a86726, trivial⟩

theorem a86728 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2168.g86728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86729 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2168.g86729 ⟨a86728, a86727, trivial⟩

theorem a86730 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86730 ⟨trivial, a86729, trivial⟩

theorem a86731 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2168.g86731 ⟨trivial, a86730, a86723, trivial⟩

theorem a86732 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2168.g86732 ⟨a86731, a86716, a86708, trivial⟩

theorem a86733 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2168.g86733 ⟨trivial, trivial, trivial⟩

theorem a86734 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86734 ⟨trivial, a86733, trivial⟩

theorem a86735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2168.g86735 ⟨trivial, trivial, trivial⟩

theorem a86736 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2168.g86736 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86737 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2168.g86737 ⟨a86736, trivial, trivial, trivial, a86735, trivial⟩

theorem a86738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2168.g86738 ⟨a86737, a86734, trivial, trivial⟩

theorem a86739 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2168.g86739 ⟨trivial, trivial, trivial⟩

theorem a86740 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86740 ⟨trivial, a86739, trivial⟩

theorem a86741 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2168.g86741 ⟨trivial, a86740, trivial, trivial, trivial⟩

theorem a86742 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2168.g86742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86743 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2168.g86743 ⟨a86742, trivial, trivial, trivial, a86741, trivial⟩

theorem a86744 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2168.g86744 ⟨a86743, a86738, trivial⟩

theorem a86745 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2168.g86745 ⟨a86744, trivial⟩

theorem a86746 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2168.g86746 ⟨trivial, trivial, trivial⟩

theorem a86747 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2168.g86747 ⟨trivial, trivial, trivial⟩

theorem a86748 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2168.g86748 ⟨trivial, trivial, trivial, trivial, a86747, trivial⟩

theorem a86749 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2168.g86749 ⟨a86748, a86746, trivial, trivial⟩

theorem a86750 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2168.g86750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2168.g86751 ⟨a86750, trivial, trivial, trivial, trivial⟩

theorem a86752 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2168.g86752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86753 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86753 ⟨trivial, a86752, trivial⟩

theorem a86754 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2168.g86754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86755 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2168.g86755 ⟨a86754, a86753, trivial, trivial, a86751, trivial⟩

theorem a86756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2168.g86756 ⟨a86755, a86749, trivial⟩

theorem a86757 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2168.g86757 ⟨a86756, trivial⟩

theorem a86758 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2168.g86758 ⟨trivial, trivial, trivial, trivial⟩

theorem a86759 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2168.g86759 ⟨trivial, a86758, trivial⟩

theorem a86760 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2169.g86760 ⟨a86759, trivial⟩

theorem a86761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2169.g86761 ⟨a86760, a86757, a86745, trivial⟩

theorem a86762 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2169.g86762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2169.g86763 ⟨a86762, trivial, trivial, trivial⟩

theorem a86764 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2169.g86764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86765 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2169.g86765 ⟨a86764, trivial, trivial, trivial, trivial⟩

theorem a86766 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2169.g86766 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86767 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2169.g86767 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86768 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2169.g86768 ⟨a86767, trivial, trivial, trivial, a86766, trivial⟩

theorem a86769 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2169.g86769 ⟨a86768, trivial, a86765, trivial⟩

theorem a86770 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2169.g86770 ⟨trivial, a86769, trivial⟩

theorem a86771 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2169.g86771 ⟨trivial, trivial, trivial, trivial⟩

theorem a86772 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2169.g86772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86773 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2169.g86773 ⟨a86772, trivial, trivial, trivial, a86771, trivial⟩

theorem a86774 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2169.g86774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86775 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2169.g86775 ⟨trivial, trivial, trivial, trivial, trivial, a86774, trivial⟩

theorem a86776 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2169.g86776 ⟨a86775, trivial, a86773, trivial⟩

theorem a86777 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2169.g86777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86778 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2169.g86778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86779 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2169.g86779 ⟨a86778, trivial, trivial, a86777, trivial⟩

theorem a86780 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2169.g86780 ⟨trivial, a86779, trivial⟩

theorem a86781 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2169.g86781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86782 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2169.g86782 ⟨trivial, trivial, trivial, a86781, trivial⟩

theorem a86783 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2169.g86783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86784 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2169.g86784 ⟨trivial, a86783, trivial⟩

theorem a86785 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2169.g86785 ⟨trivial, a86784, trivial, trivial, trivial, a86782, trivial⟩

theorem a86786 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2169.g86786 ⟨a86785, a86780, trivial, trivial, trivial, a86776, trivial⟩

theorem a86787 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2169.g86787 ⟨a86786, a86770, a86763, trivial, trivial⟩

theorem a86788 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2169.g86788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86789 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2169.g86789 ⟨trivial, trivial, trivial, trivial⟩

theorem a86790 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2169.g86790 ⟨trivial, trivial, trivial⟩

theorem a86791 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2169.g86791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86792 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2169.g86792 ⟨a86791, trivial, trivial, trivial, a86790, trivial⟩

theorem a86793 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2169.g86793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86794 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2169.g86794 ⟨a86793, trivial, a86792, trivial⟩

theorem a86795 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2169.g86795 ⟨trivial, a86794, trivial⟩

theorem a86796 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2169.g86796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86797 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2169.g86797 ⟨trivial, trivial, trivial, a86796, trivial⟩

theorem a86798 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2169.g86798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86799 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2169.g86799 ⟨trivial, trivial, trivial, a86798, trivial⟩

theorem a86800 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2170.g86800 ⟨trivial, a86799, trivial⟩

theorem a86801 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2170.g86801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86802 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2170.g86802 ⟨a86801, a86800, trivial, trivial, trivial, trivial, trivial, a86797, trivial⟩

theorem a86803 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2170.g86803 ⟨a86802, a86795, a86789, a86788, trivial, trivial⟩

theorem a86804 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2170.g86804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86805 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2170.g86805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86806 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2170.g86806 ⟨a86805, trivial, trivial, a86804, trivial⟩

theorem a86807 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2170.g86807 ⟨trivial, a86806, trivial⟩

theorem a86808 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2170.g86808 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86809 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2170.g86809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a86808, trivial⟩

theorem a86810 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2170.g86810 ⟨a86809, a86807, trivial, trivial, trivial, trivial⟩

theorem a86811 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2170.g86811 ⟨trivial, a86810, trivial⟩

theorem a86812 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2170.g86812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86813 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2170.g86813 ⟨trivial, trivial, trivial, a86812, trivial⟩

theorem a86814 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2170.g86814 ⟨trivial, a86813, trivial⟩

theorem a86815 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2170.g86815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86816 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2170.g86816 ⟨a86815, a86814, trivial, trivial, trivial, trivial, trivial⟩

theorem a86817 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2170.g86817 ⟨trivial, trivial, trivial⟩

theorem a86818 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2170.g86818 ⟨trivial, a86817, trivial, trivial, trivial, trivial, trivial⟩

theorem a86819 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2170.g86819 ⟨trivial, a86818, trivial⟩

theorem a86820 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2170.g86820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86821 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2170.g86821 ⟨a86820, a86819, trivial, trivial, trivial, trivial, a86816, trivial⟩

theorem a86822 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2170.g86822 ⟨a86821, a86811, trivial, trivial, trivial, a86803, trivial⟩

theorem a86823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2170.g86823 ⟨a86822, a86787, trivial⟩

theorem a86824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2170.g86824 ⟨a86823, trivial⟩

theorem a86825 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2170.g86825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86826 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2170.g86826 ⟨a86825, trivial, trivial, trivial, trivial⟩

theorem a86827 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2170.g86827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86828 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2170.g86828 ⟨a86827, a86826, trivial⟩

theorem a86829 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2170.g86829 ⟨a86828, trivial⟩

theorem a86830 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2170.g86830 ⟨a86829, a86824, trivial⟩

theorem a86831 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2170.g86831 ⟨trivial, trivial, trivial, trivial⟩

theorem a86832 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2170.g86832 ⟨trivial, a86831, trivial⟩

theorem a86833 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2170.g86833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86834 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2170.g86834 ⟨a86833, a86832, trivial, trivial⟩

theorem a86835 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2170.g86835 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86836 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2170.g86836 ⟨a86835, a86834, trivial⟩

theorem a86837 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2170.g86837 ⟨a86836, trivial⟩

theorem a86838 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2170.g86838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86839 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2170.g86839 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86840 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2171.g86840 ⟨trivial, trivial, trivial, trivial, trivial, a86839, trivial⟩

theorem a86841 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2171.g86841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86842 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2171.g86842 ⟨a86841, trivial, trivial, a86840, trivial⟩

theorem a86843 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86843 ⟨trivial, a86842, trivial⟩

theorem a86844 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2171.g86844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86845 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2171.g86845 ⟨trivial, trivial, trivial, a86844, trivial⟩

theorem a86846 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2171.g86846 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86847 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86847 ⟨trivial, a86846, trivial⟩

theorem a86848 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2171.g86848 ⟨trivial, a86847, trivial, trivial, trivial, trivial, a86845, trivial⟩

theorem a86849 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2171.g86849 ⟨a86848, a86843, a86838, trivial, trivial⟩

theorem a86850 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2171.g86850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86851 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2171.g86851 ⟨trivial, trivial, trivial, a86850, trivial⟩

theorem a86852 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86852 ⟨trivial, a86851, trivial⟩

theorem a86853 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2171.g86853 ⟨trivial, a86852, trivial, trivial, trivial, trivial⟩

theorem a86854 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2171.g86854 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86855 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86855 ⟨trivial, a86854, trivial⟩

theorem a86856 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2171.g86856 ⟨trivial, a86855, trivial, trivial, trivial, trivial⟩

theorem a86857 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86857 ⟨trivial, a86856, trivial⟩

theorem a86858 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2171.g86858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86859 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2171.g86859 ⟨a86858, a86857, trivial, trivial, trivial, a86853, trivial⟩

theorem a86860 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2171.g86860 ⟨a86859, a86849, trivial⟩

theorem a86861 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2171.g86861 ⟨a86860, trivial⟩

theorem a86862 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2171.g86862 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86863 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2171.g86863 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86864 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2171.g86864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a86863, trivial⟩

theorem a86865 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2171.g86865 ⟨trivial, trivial, trivial, a86864, trivial⟩

theorem a86866 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86866 ⟨trivial, a86865, trivial⟩

theorem a86867 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2171.g86867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86868 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2171.g86868 ⟨a86867, a86866, a86862, trivial, trivial⟩

theorem a86869 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2171.g86869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86870 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2171.g86870 ⟨a86869, a86868, trivial⟩

theorem a86871 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2171.g86871 ⟨a86870, trivial⟩

theorem a86872 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2171.g86872 ⟨a86871, a86861, a86837, trivial, trivial⟩

theorem a86873 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2171.g86873 ⟨a86872, a86830, a86761, trivial⟩

theorem a86874 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2171.g86874 ⟨a86873, trivial⟩

theorem a86875 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2171.g86875 ⟨trivial, trivial, trivial, trivial⟩

theorem a86876 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86876 ⟨trivial, a86875, trivial⟩

theorem a86877 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2171.g86877 ⟨trivial, a86876, trivial, trivial, trivial⟩

theorem a86878 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86878 ⟨trivial, a86877, trivial⟩

theorem a86879 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2171.g86879 ⟨trivial, a86878, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
