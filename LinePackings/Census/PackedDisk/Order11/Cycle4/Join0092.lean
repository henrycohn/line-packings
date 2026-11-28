module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0368
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0369
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0370
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0371
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0086
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0087
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0089
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0090
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0091

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a14720 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0368.g14720 ⟨a14719, a14711, a14683, trivial, a14680, trivial⟩

theorem a14721 : GoodAt (mkPar 11 4) tab11 [0, 1, 6, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0368.g14721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14722 : GoodAt (mkPar 11 4) tab11 [1, 6, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14722 ⟨trivial, a14721, trivial⟩

theorem a14723 : GoodAt (mkPar 11 4) tab11 [6, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0368.g14723 ⟨a14722, a14720, trivial⟩

theorem a14724 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0368.g14724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14725 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0368.g14725 ⟨trivial, trivial, trivial, trivial⟩

theorem a14726 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0368.g14726 ⟨trivial, trivial, trivial, trivial⟩

theorem a14727 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0368.g14727 ⟨trivial, a14726, trivial, a14725, trivial⟩

theorem a14728 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14728 ⟨trivial, a14727, trivial⟩

theorem a14729 : GoodAt (mkPar 11 4) tab11 [0, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0368.g14729 ⟨trivial, a14728, trivial, trivial, a14724, trivial⟩

theorem a14730 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0368.g14730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14731 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14731 ⟨trivial, a14730, trivial⟩

theorem a14732 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0368.g14732 ⟨trivial, a14731, trivial, trivial, trivial, trivial⟩

theorem a14733 : GoodAt (mkPar 11 4) tab11 [1, 4, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0368.g14733 ⟨a14732, trivial⟩

theorem a14734 : GoodAt (mkPar 11 4) tab11 [4, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0368.g14734 ⟨trivial, a14733, trivial, trivial⟩

theorem a14735 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0368.g14735 ⟨trivial, trivial, trivial, trivial⟩

theorem a14736 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0368.g14736 ⟨trivial, trivial, trivial, a14735, trivial⟩

theorem a14737 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0368.g14737 ⟨trivial, trivial, trivial, trivial⟩

theorem a14738 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14738 ⟨trivial, a14737, trivial⟩

theorem a14739 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14739 ⟨trivial, a14738, trivial⟩

theorem a14740 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0368.g14740 ⟨trivial, a14739, trivial, trivial, trivial⟩

theorem a14741 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0368.g14741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14742 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14742 ⟨trivial, a14741, trivial⟩

theorem a14743 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0368.g14743 ⟨trivial, a14742, trivial, trivial⟩

theorem a14744 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0368.g14744 ⟨trivial, a14743, trivial, a14740, trivial⟩

theorem a14745 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14745 ⟨trivial, a14744, trivial⟩

theorem a14746 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0368.g14746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14747 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0368.g14747 ⟨a14746, a14745, trivial, trivial, trivial, a14736, trivial⟩

theorem a14748 : GoodAt (mkPar 11 4) tab11 [6, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0368.g14748 ⟨trivial, a14747, trivial⟩

theorem a14749 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 6, 7, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0368.g14749 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14750 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 7, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0368.g14750 ⟨a14749, trivial⟩

theorem a14751 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block0368.g14751 ⟨a14750, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14752 : GoodAt (mkPar 11 4) tab11 [6, 7, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0368.g14752 ⟨a14751, trivial⟩

theorem a14753 : GoodAt (mkPar 11 4) tab11 [7, 7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block0368.g14753 ⟨a14752, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14754 : GoodAt (mkPar 11 4) tab11 [7, 7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0368.g14754 ⟨a14753, a14748, trivial, a14734, trivial, trivial, trivial, a14729, trivial⟩

theorem a14755 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block0368.g14755 ⟨a14754, a14723, trivial, a14668, a14652, trivial, trivial, a14647, trivial⟩

theorem a14756 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block0368.g14756 ⟨a14755, a14622, trivial, a14457, a14415, trivial, trivial, a14409, trivial⟩

theorem a14757 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0368.g14757 ⟨a14756, a14347, a14058, trivial, a14009, trivial⟩

theorem a14758 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0368.g14758 ⟨a14757, a13803, trivial⟩

theorem a14759 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0368.g14759 ⟨trivial, trivial, trivial⟩

theorem a14760 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14760 ⟨trivial, a14759, trivial⟩

theorem a14761 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0369.g14761 ⟨trivial, a14760, trivial, trivial⟩

theorem a14762 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0369.g14762 ⟨a14761, trivial, trivial⟩

theorem a14763 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0369.g14763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14764 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0369.g14764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14765 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14765 ⟨trivial, a14764, trivial⟩

theorem a14766 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0369.g14766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14767 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0369.g14767 ⟨a14766, a14765, a14763, trivial⟩

theorem a14768 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0369.g14768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14769 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0369.g14769 ⟨a14768, trivial, trivial⟩

theorem a14770 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14770 ⟨trivial, a14769, trivial⟩

theorem a14771 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0369.g14771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14772 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0369.g14772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14771, trivial⟩

theorem a14773 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0369.g14773 ⟨a14772, a14770, a14767, trivial⟩

theorem a14774 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14774 ⟨trivial, a14773, trivial⟩

theorem a14775 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0369.g14775 ⟨trivial, trivial, trivial, trivial⟩

theorem a14776 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0369.g14776 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14777 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0369.g14777 ⟨trivial, trivial, trivial⟩

theorem a14778 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0369.g14778 ⟨trivial, a14777, trivial, a14776, trivial⟩

theorem a14779 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14779 ⟨trivial, a14778, trivial⟩

theorem a14780 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0369.g14780 ⟨trivial, a14779, trivial, trivial, trivial, trivial, a14775, trivial⟩

theorem a14781 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0369.g14781 ⟨a14780, a14774, trivial, trivial, trivial, trivial, trivial⟩

theorem a14782 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0369.g14782 ⟨a14781, trivial, trivial⟩

theorem a14783 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0369.g14783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14784 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14784 ⟨trivial, a14783, trivial⟩

theorem a14785 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0369.g14785 ⟨trivial, a14784, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14786 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0369.g14786 ⟨a14785, trivial, trivial, trivial⟩

theorem a14787 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0369.g14787 ⟨a14786, a14782, trivial⟩

theorem a14788 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0369.g14788 ⟨trivial, trivial, trivial⟩

theorem a14789 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0369.g14789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14790 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0369.g14790 ⟨a14789, trivial, trivial, trivial, trivial⟩

theorem a14791 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0369.g14791 ⟨trivial, trivial, trivial, trivial⟩

theorem a14792 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14792 ⟨trivial, a14791, trivial⟩

theorem a14793 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0369.g14793 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14794 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0369.g14794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14793, trivial⟩

theorem a14795 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0369.g14795 ⟨a14794, a14792, trivial, a14790, trivial⟩

theorem a14796 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14796 ⟨trivial, a14795, trivial⟩

theorem a14797 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0369.g14797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14798 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0369.g14798 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14799 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0369.g14799 ⟨trivial, a14798, trivial⟩

theorem a14800 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0370.g14800 ⟨trivial, a14799, trivial, trivial, trivial, trivial, a14797, trivial⟩

theorem a14801 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0370.g14801 ⟨a14800, a14796, trivial, trivial, trivial, trivial, trivial⟩

theorem a14802 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0370.g14802 ⟨a14801, a14788, trivial, trivial⟩

theorem a14803 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0370.g14803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14804 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0370.g14804 ⟨a14803, trivial, trivial, trivial⟩

theorem a14805 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0370.g14805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14806 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0370.g14806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14805, trivial⟩

theorem a14807 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0370.g14807 ⟨a14806, trivial, a14804, trivial⟩

theorem a14808 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0370.g14808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14809 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0370.g14809 ⟨a14808, trivial, trivial, trivial, trivial⟩

theorem a14810 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14810 ⟨trivial, a14809, trivial⟩

theorem a14811 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14811 ⟨trivial, a14810, trivial⟩

theorem a14812 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0370.g14812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14813 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0370.g14813 ⟨trivial, trivial, trivial, trivial⟩

theorem a14814 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14814 ⟨trivial, a14813, trivial⟩

theorem a14815 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0370.g14815 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14816 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0370.g14816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14815, trivial⟩

theorem a14817 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0370.g14817 ⟨a14816, a14814, trivial, a14812, trivial⟩

theorem a14818 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14818 ⟨trivial, a14817, trivial⟩

theorem a14819 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0370.g14819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14820 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0370.g14820 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14821 : GoodAt (mkPar 11 4) tab11 [5, 6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14821 ⟨trivial, a14820, trivial⟩

theorem a14822 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0370.g14822 ⟨trivial, a14821, trivial, trivial, trivial, trivial, a14819, trivial⟩

theorem a14823 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0370.g14823 ⟨a14822, a14818, a14811, trivial, trivial, trivial, a14807, trivial⟩

theorem a14824 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0370.g14824 ⟨a14823, trivial, trivial⟩

theorem a14825 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0370.g14825 ⟨trivial, trivial, trivial⟩

theorem a14826 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0370.g14826 ⟨a14825, a14824, trivial⟩

theorem a14827 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0370.g14827 ⟨trivial, trivial, trivial, trivial⟩

theorem a14828 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0370.g14828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14829 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14829 ⟨trivial, a14828, trivial⟩

theorem a14830 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0370.g14830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14831 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0370.g14831 ⟨a14830, a14829, trivial, trivial, trivial, trivial, trivial, a14827, trivial⟩

theorem a14832 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0370.g14832 ⟨a14831, trivial, trivial, trivial⟩

theorem a14833 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0370.g14833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14834 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0370.g14834 ⟨a14833, trivial, trivial, trivial⟩

theorem a14835 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0370.g14835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14836 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0370.g14836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14835, trivial⟩

theorem a14837 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0370.g14837 ⟨a14836, trivial, a14834, trivial⟩

theorem a14838 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0370.g14838 ⟨trivial, a14837, trivial⟩

theorem a14839 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0370.g14839 ⟨trivial, trivial, trivial, trivial⟩

theorem a14840 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14841 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14841 ⟨trivial, a14840, trivial⟩

theorem a14842 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0371.g14842 ⟨trivial, a14841, trivial, trivial, trivial, trivial, trivial, a14839, trivial⟩

theorem a14843 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0371.g14843 ⟨a14842, a14838, trivial, trivial, trivial⟩

theorem a14844 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14844 ⟨trivial, a14843, trivial⟩

theorem a14845 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14846 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14846 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14847 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14847 ⟨trivial, a14846, trivial⟩

theorem a14848 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0371.g14848 ⟨trivial, a14847, trivial, trivial, trivial, trivial⟩

theorem a14849 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14849 ⟨trivial, a14848, trivial⟩

theorem a14850 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0371.g14850 ⟨trivial, a14849, trivial, trivial, trivial, trivial, trivial, a14845, trivial⟩

theorem a14851 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0371.g14851 ⟨a14850, a14844, trivial, trivial, a14832, trivial⟩

theorem a14852 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0371.g14852 ⟨a14851, a14826, a14802, trivial⟩

theorem a14853 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0371.g14853 ⟨trivial, trivial, trivial, trivial⟩

theorem a14854 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0371.g14854 ⟨a14853, trivial⟩

theorem a14855 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0371.g14855 ⟨a14854, a14852, trivial⟩

theorem a14856 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14856 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14857 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14857 ⟨trivial, a14856, trivial⟩

theorem a14858 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0371.g14858 ⟨trivial, a14857, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14859 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0371.g14859 ⟨a14858, trivial, trivial, trivial⟩

theorem a14860 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0371.g14860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14861 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0371.g14861 ⟨a14860, trivial, trivial⟩

theorem a14862 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14862 ⟨trivial, a14861, trivial⟩

theorem a14863 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14864 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14864 ⟨trivial, a14863, trivial⟩

theorem a14865 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0371.g14865 ⟨trivial, a14864, trivial, trivial, trivial, trivial⟩

theorem a14866 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0371.g14866 ⟨a14865, a14862, a14859, trivial⟩

theorem a14867 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0371.g14867 ⟨trivial, trivial, trivial, trivial⟩

theorem a14868 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0371.g14868 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14869 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14869 ⟨trivial, a14868, trivial⟩

theorem a14870 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0371.g14870 ⟨trivial, a14869, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14871 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block0371.g14871 ⟨a14870, trivial, a14867, trivial, trivial⟩

theorem a14872 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0371.g14872 ⟨trivial, trivial, trivial, trivial⟩

theorem a14873 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0371.g14873 ⟨trivial, trivial, trivial, trivial⟩

theorem a14874 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0371.g14874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14875 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0371.g14875 ⟨a14874, trivial, trivial, trivial, trivial⟩

theorem a14876 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0371.g14876 ⟨trivial, a14875, trivial⟩

theorem a14877 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0371.g14877 ⟨trivial, a14876, a14873, trivial⟩

theorem a14878 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0371.g14878 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14879 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0371.g14879 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
