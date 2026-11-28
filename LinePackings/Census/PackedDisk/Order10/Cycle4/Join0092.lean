module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0368
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0369
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0370
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0371
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0091

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a14720 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14720 ⟨trivial, a14719, trivial⟩

theorem a14721 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0368.g14721 ⟨trivial, a14720, trivial, trivial, trivial, trivial, a14716, trivial⟩

theorem a14722 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0368.g14722 ⟨a14721, a14714, trivial, trivial, trivial, trivial, a14700, trivial⟩

theorem a14723 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0368.g14723 ⟨a14722, a14694, a14673, trivial, trivial, a14672, trivial⟩

theorem a14724 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0368.g14724 ⟨a14723, trivial, trivial⟩

theorem a14725 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0368.g14725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14726 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 31 Block0368.g14726 ⟨a14725, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14727 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0368.g14727 ⟨a14726, trivial, trivial⟩

theorem a14728 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14728 ⟨trivial, a14727, trivial⟩

theorem a14729 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0368.g14729 ⟨a14728, a14724, trivial⟩

theorem a14730 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0368.g14730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14731 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14731 ⟨trivial, a14730, trivial⟩

theorem a14732 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0368.g14732 ⟨trivial, trivial, trivial, trivial⟩

theorem a14733 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14733 ⟨trivial, a14732, trivial⟩

theorem a14734 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0368.g14734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14735 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0368.g14735 ⟨a14734, a14733, trivial, a14731, trivial⟩

theorem a14736 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0368.g14736 ⟨a14735, trivial, trivial⟩

theorem a14737 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0368.g14737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14738 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0368.g14738 ⟨a14737, trivial, trivial, trivial⟩

theorem a14739 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0368.g14739 ⟨a14738, a14736, trivial⟩

theorem a14740 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0368.g14740 ⟨trivial, trivial, trivial⟩

theorem a14741 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14741 ⟨trivial, a14740, trivial⟩

theorem a14742 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0368.g14742 ⟨trivial, a14741, trivial, trivial, trivial⟩

theorem a14743 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14743 ⟨trivial, a14742, trivial⟩

theorem a14744 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0368.g14744 ⟨trivial, trivial, trivial, trivial⟩

theorem a14745 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0368.g14745 ⟨trivial, trivial, trivial, trivial, trivial, a14744, trivial⟩

theorem a14746 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0368.g14746 ⟨a14745, trivial, trivial, a14743, trivial⟩

theorem a14747 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0368.g14747 ⟨a14746, a14739, trivial⟩

theorem a14748 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0368.g14748 ⟨trivial, trivial, trivial⟩

theorem a14749 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0368.g14749 ⟨trivial, trivial, a14748, trivial⟩

theorem a14750 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0368.g14750 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14751 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block0368.g14751 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a14750, trivial⟩

theorem a14752 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0368.g14752 ⟨a14751, trivial, trivial, trivial, a14749, trivial⟩

theorem a14753 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0368.g14753 ⟨a14752, a14747, trivial⟩

theorem a14754 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0368.g14754 ⟨trivial, trivial, trivial⟩

theorem a14755 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0368.g14755 ⟨a14754, a14753, trivial⟩

theorem a14756 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0368.g14756 ⟨trivial, trivial, trivial, trivial⟩

theorem a14757 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0368.g14757 ⟨trivial, trivial, trivial, trivial, a14756, trivial⟩

theorem a14758 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0368.g14758 ⟨a14757, trivial, trivial⟩

theorem a14759 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0368.g14759 ⟨a14758, trivial⟩

theorem a14760 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0369.g14760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14761 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0369.g14761 ⟨a14760, a14759, trivial⟩

theorem a14762 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0369.g14762 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14763 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0369.g14763 ⟨a14762, trivial, a14761, trivial⟩

theorem a14764 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0369.g14764 ⟨trivial, trivial, trivial, trivial⟩

theorem a14765 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0369.g14765 ⟨trivial, trivial, a14764, trivial⟩

theorem a14766 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0369.g14766 ⟨trivial, trivial, trivial⟩

theorem a14767 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14767 ⟨trivial, a14766, trivial⟩

theorem a14768 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14768 ⟨trivial, a14767, trivial⟩

theorem a14769 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0369.g14769 ⟨trivial, a14768, trivial, trivial, trivial⟩

theorem a14770 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0369.g14770 ⟨trivial, trivial, trivial, trivial⟩

theorem a14771 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14771 ⟨trivial, a14770, trivial⟩

theorem a14772 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0369.g14772 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14773 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0369.g14773 ⟨a14772, a14771, trivial, trivial⟩

theorem a14774 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14774 ⟨trivial, a14773, trivial⟩

theorem a14775 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0369.g14775 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14776 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0369.g14776 ⟨a14775, a14774, trivial⟩

theorem a14777 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0369.g14777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14778 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0369.g14778 ⟨a14777, trivial, a14776, trivial⟩

theorem a14779 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14779 ⟨trivial, a14778, trivial⟩

theorem a14780 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0369.g14780 ⟨trivial, trivial, trivial, trivial⟩

theorem a14781 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0369.g14781 ⟨a14780, trivial⟩

theorem a14782 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0369.g14782 ⟨trivial, trivial, a14781, trivial⟩

theorem a14783 : GoodAt (mkPar 10 4) tab10 [0, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0369.g14783 ⟨trivial, trivial, trivial, a14782, trivial⟩

theorem a14784 : GoodAt (mkPar 10 4) tab10 [0, 2, 5, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0369.g14784 ⟨trivial, trivial, trivial, trivial⟩

theorem a14785 : GoodAt (mkPar 10 4) tab10 [2, 5, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14785 ⟨trivial, a14784, trivial⟩

theorem a14786 : GoodAt (mkPar 10 4) tab10 [5, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0369.g14786 ⟨trivial, a14785, trivial, trivial, trivial⟩

theorem a14787 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 7, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0369.g14787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14788 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 7, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14788 ⟨trivial, a14787, trivial⟩

theorem a14789 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0369.g14789 ⟨trivial, trivial, a14788, trivial⟩

theorem a14790 : GoodAt (mkPar 10 4) tab10 [0, 7, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0369.g14790 ⟨trivial, trivial, trivial, a14789, trivial⟩

theorem a14791 : GoodAt (mkPar 10 4) tab10 [7, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14791 ⟨trivial, a14790, trivial⟩

theorem a14792 : GoodAt (mkPar 10 4) tab10 [8, 7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0369.g14792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14793 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 94 Block0369.g14793 ⟨a14792, a14791, trivial, a14786, trivial, trivial, trivial, trivial, a14783, trivial⟩

theorem a14794 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 38 Block0369.g14794 ⟨a14793, a14779, trivial, a14769, a14765, trivial, trivial, a14763, trivial⟩

theorem a14795 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0369.g14795 ⟨a14794, a14755, trivial, trivial⟩

theorem a14796 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0369.g14796 ⟨trivial, trivial, trivial⟩

theorem a14797 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0369.g14797 ⟨trivial, trivial, trivial, a14796, trivial⟩

theorem a14798 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0369.g14798 ⟨a14797, trivial, trivial⟩

theorem a14799 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0369.g14799 ⟨trivial, trivial, trivial, trivial⟩

theorem a14800 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0370.g14800 ⟨a14799, a14798, trivial⟩

theorem a14801 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0370.g14801 ⟨trivial, trivial, trivial⟩

theorem a14802 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14802 ⟨trivial, a14801, trivial⟩

theorem a14803 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0370.g14803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14804 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0370.g14804 ⟨a14803, a14802, trivial, trivial, trivial⟩

theorem a14805 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0370.g14805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14806 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0370.g14806 ⟨a14805, a14804, trivial⟩

theorem a14807 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0370.g14807 ⟨trivial, trivial, trivial⟩

theorem a14808 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14808 ⟨trivial, a14807, trivial⟩

theorem a14809 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0370.g14809 ⟨trivial, trivial, trivial, trivial⟩

theorem a14810 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0370.g14810 ⟨trivial, trivial, trivial⟩

theorem a14811 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0370.g14811 ⟨trivial, a14810, trivial, trivial, trivial, a14809, trivial⟩

theorem a14812 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0370.g14812 ⟨a14811, a14808, trivial, trivial, a14806, trivial⟩

theorem a14813 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0370.g14813 ⟨a14812, a14800, trivial⟩

theorem a14814 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0370.g14814 ⟨trivial, trivial, trivial, trivial⟩

theorem a14815 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14815 ⟨trivial, a14814, trivial⟩

theorem a14816 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14816 ⟨trivial, a14815, trivial⟩

theorem a14817 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0370.g14817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14818 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0370.g14818 ⟨a14817, a14816, trivial, trivial⟩

theorem a14819 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0370.g14819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14820 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0370.g14820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14819, trivial⟩

theorem a14821 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0370.g14821 ⟨a14820, trivial, trivial, trivial, a14818, trivial⟩

theorem a14822 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0370.g14822 ⟨a14821, a14813, trivial⟩

theorem a14823 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14823 ⟨trivial, a14822, trivial⟩

theorem a14824 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0370.g14824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14825 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0370.g14825 ⟨a14824, trivial, trivial⟩

theorem a14826 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0370.g14826 ⟨a14825, trivial⟩

theorem a14827 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0370.g14827 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14828 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0370.g14828 ⟨a14827, a14826, trivial⟩

theorem a14829 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0370.g14829 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14830 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0370.g14830 ⟨a14829, trivial, a14828, trivial⟩

theorem a14831 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0370.g14831 ⟨trivial, trivial, trivial, trivial⟩

theorem a14832 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0370.g14832 ⟨trivial, trivial, a14831, trivial⟩

theorem a14833 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0370.g14833 ⟨trivial, trivial, trivial, trivial⟩

theorem a14834 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14834 ⟨trivial, a14833, trivial⟩

theorem a14835 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0370.g14835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14836 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14836 ⟨trivial, a14835, trivial⟩

theorem a14837 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14837 ⟨trivial, a14836, trivial⟩

theorem a14838 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0370.g14838 ⟨trivial, trivial, trivial⟩

theorem a14839 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0370.g14839 ⟨trivial, trivial, trivial, trivial, trivial, a14838, trivial⟩

theorem a14840 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0371.g14840 ⟨a14839, a14837, a14834, trivial⟩

theorem a14841 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14842 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0371.g14842 ⟨trivial, trivial, trivial, trivial, trivial, a14841, trivial⟩

theorem a14843 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0371.g14843 ⟨a14842, trivial, a14840, trivial⟩

theorem a14844 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14844 ⟨trivial, a14843, trivial⟩

theorem a14845 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0371.g14845 ⟨trivial, trivial, trivial, trivial⟩

theorem a14846 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0371.g14846 ⟨trivial, trivial, trivial, a14845, trivial⟩

theorem a14847 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14847 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14848 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0371.g14848 ⟨trivial, trivial, trivial⟩

theorem a14849 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0371.g14849 ⟨trivial, a14848, trivial, a14847, trivial⟩

theorem a14850 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14850 ⟨trivial, a14849, trivial⟩

theorem a14851 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0371.g14851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14852 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0371.g14852 ⟨a14851, a14850, trivial, trivial, trivial, trivial, trivial, a14846, trivial⟩

theorem a14853 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block0371.g14853 ⟨a14852, a14844, trivial, a14832, trivial, trivial, a14830, trivial⟩

theorem a14854 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0371.g14854 ⟨a14853, a14823, trivial, trivial⟩

theorem a14855 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0371.g14855 ⟨trivial, trivial, trivial⟩

theorem a14856 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14856 ⟨trivial, a14855, trivial⟩

theorem a14857 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0371.g14857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14858 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0371.g14858 ⟨a14857, a14856, trivial, trivial⟩

theorem a14859 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14859 ⟨trivial, a14858, trivial⟩

theorem a14860 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0371.g14860 ⟨a14859, a14854, trivial⟩

theorem a14861 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0371.g14861 ⟨trivial, trivial, trivial, trivial⟩

theorem a14862 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0371.g14862 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14863 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0371.g14863 ⟨a14862, trivial, trivial, trivial⟩

theorem a14864 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14864 ⟨trivial, a14863, trivial⟩

theorem a14865 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0371.g14865 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14866 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0371.g14866 ⟨a14865, a14864, trivial⟩

theorem a14867 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0371.g14867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14868 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0371.g14868 ⟨a14867, trivial, a14866, trivial⟩

theorem a14869 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14869 ⟨trivial, a14868, trivial⟩

theorem a14870 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0371.g14870 ⟨trivial, trivial, trivial⟩

theorem a14871 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0371.g14871 ⟨trivial, trivial, trivial, a14870, trivial⟩

theorem a14872 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14873 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14873 ⟨trivial, a14872, trivial⟩

theorem a14874 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0371.g14874 ⟨trivial, trivial, a14873, trivial⟩

theorem a14875 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0371.g14875 ⟨trivial, trivial, trivial, a14874, trivial⟩

theorem a14876 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14876 ⟨trivial, a14875, trivial⟩

theorem a14877 : GoodAt (mkPar 10 4) tab10 [8, 3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block0371.g14877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14878 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 126 Block0371.g14878 ⟨a14877, a14876, trivial, trivial, trivial, trivial, trivial, trivial, a14871, trivial⟩

theorem a14879 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0371.g14879 ⟨a14878, a14869, a14861, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
