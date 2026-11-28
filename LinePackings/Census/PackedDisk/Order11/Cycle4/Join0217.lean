module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0868
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0869
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0870
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0871
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0216

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a34720 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0868.g34720 ⟨a34719, a34716, trivial⟩

theorem a34721 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0868.g34721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34722 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0868.g34722 ⟨a34721, trivial, trivial, trivial, trivial⟩

theorem a34723 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0868.g34723 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34724 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0868.g34724 ⟨a34723, trivial, trivial, trivial, trivial⟩

theorem a34725 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34725 ⟨trivial, a34724, trivial⟩

theorem a34726 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0868.g34726 ⟨trivial, a34725, a34722, trivial⟩

theorem a34727 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0868.g34727 ⟨a34726, a34720, a34674, trivial⟩

theorem a34728 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34728 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34729 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0868.g34729 ⟨trivial, trivial, trivial, a34728, trivial, trivial⟩

theorem a34730 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34731 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0868.g34731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34732 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0868.g34732 ⟨trivial, trivial, a34731, trivial⟩

theorem a34733 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0868.g34733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34734 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0868.g34734 ⟨a34733, trivial, a34732, trivial, trivial⟩

theorem a34735 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0868.g34735 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34736 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34736 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34737 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0868.g34737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34738 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34738 ⟨trivial, a34737, trivial⟩

theorem a34739 : GoodAt (mkPar 11 4) tab11 [0, 7, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34740 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0868.g34740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a34739, trivial⟩

theorem a34741 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0868.g34741 ⟨a34740, a34738, trivial, a34736, a34735, trivial, trivial, a34734, trivial⟩

theorem a34742 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0868.g34742 ⟨a34741, a34730, a34729, trivial, trivial⟩

theorem a34743 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0868.g34743 ⟨trivial, trivial, trivial, trivial⟩

theorem a34744 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0868.g34744 ⟨trivial, trivial, trivial, trivial⟩

theorem a34745 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34745 ⟨trivial, a34744, trivial⟩

theorem a34746 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0868.g34746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34747 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0868.g34747 ⟨a34746, a34745, trivial, trivial, trivial⟩

theorem a34748 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0868.g34748 ⟨trivial, trivial, a34747, trivial⟩

theorem a34749 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34749 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34750 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34750 ⟨trivial, a34749, trivial⟩

theorem a34751 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34751 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34752 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0868.g34752 ⟨a34751, a34750, a34748, trivial⟩

theorem a34753 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0868.g34753 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34754 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0868.g34754 ⟨a34753, trivial, trivial, trivial⟩

theorem a34755 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34755 ⟨trivial, a34754, trivial⟩

theorem a34756 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0868.g34756 ⟨trivial, trivial, trivial, trivial⟩

theorem a34757 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0868.g34757 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a34756, trivial⟩

theorem a34758 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0868.g34758 ⟨a34757, a34755, trivial, trivial, trivial⟩

theorem a34759 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34759 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34760 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0869.g34760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34761 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0869.g34761 ⟨a34760, trivial, trivial, trivial, trivial⟩

theorem a34762 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34762 ⟨trivial, a34761, trivial⟩

theorem a34763 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0869.g34763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34764 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0869.g34764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34765 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34765 ⟨trivial, a34764, trivial⟩

theorem a34766 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0869.g34766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34767 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0869.g34767 ⟨a34766, a34765, trivial, trivial, trivial, trivial, a34763, trivial⟩

theorem a34768 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0869.g34768 ⟨a34767, a34762, trivial, a34759, trivial, trivial⟩

theorem a34769 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34769 ⟨trivial, a34768, trivial⟩

theorem a34770 : GoodAt (mkPar 11 4) tab11 [2, 4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0869.g34770 ⟨trivial, trivial, trivial, trivial⟩

theorem a34771 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0869.g34771 ⟨a34770, a34769, a34758, trivial⟩

theorem a34772 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0869.g34772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34773 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0869.g34773 ⟨trivial, trivial, trivial, a34772, trivial, trivial⟩

theorem a34774 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0869.g34774 ⟨trivial, trivial, trivial⟩

theorem a34775 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0869.g34775 ⟨trivial, a34774, trivial, trivial, trivial⟩

theorem a34776 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0869.g34776 ⟨trivial, trivial, trivial⟩

theorem a34777 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0869.g34777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34778 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0869.g34778 ⟨a34777, trivial, a34776, trivial, trivial⟩

theorem a34779 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34779 ⟨trivial, a34778, trivial⟩

theorem a34780 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0869.g34780 ⟨trivial, trivial, trivial, trivial⟩

theorem a34781 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0869.g34781 ⟨trivial, trivial, a34780, trivial, trivial⟩

theorem a34782 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0869.g34782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34783 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0869.g34783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34784 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34784 ⟨trivial, a34783, trivial⟩

theorem a34785 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0869.g34785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34786 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0869.g34786 ⟨a34785, a34784, trivial, trivial, a34782, trivial, trivial, a34781, trivial⟩

theorem a34787 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0869.g34787 ⟨a34786, a34779, a34775, a34773, trivial, trivial⟩

theorem a34788 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34788 ⟨trivial, a34787, trivial⟩

theorem a34789 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0869.g34789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34790 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0869.g34790 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34791 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34791 ⟨trivial, a34790, trivial⟩

theorem a34792 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0869.g34792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34793 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0869.g34793 ⟨a34792, a34791, trivial, a34789, trivial, trivial⟩

theorem a34794 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0869.g34794 ⟨trivial, trivial, trivial, trivial⟩

theorem a34795 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0869.g34795 ⟨trivial, trivial, a34794, trivial⟩

theorem a34796 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0869.g34796 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34797 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 5, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0869.g34797 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34798 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 5, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34798 ⟨trivial, a34797, trivial⟩

theorem a34799 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0869.g34799 ⟨trivial, a34798, trivial, trivial, trivial, trivial, trivial⟩

theorem a34800 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34800 ⟨trivial, a34799, trivial⟩

theorem a34801 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0870.g34801 ⟨trivial, a34800, a34796, trivial⟩

theorem a34802 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0870.g34802 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34803 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34803 ⟨trivial, a34802, trivial⟩

theorem a34804 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0870.g34804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34805 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0870.g34805 ⟨a34804, a34803, trivial, trivial, trivial, trivial, trivial⟩

theorem a34806 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34806 ⟨trivial, a34805, trivial⟩

theorem a34807 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0870.g34807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34808 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0870.g34808 ⟨a34807, a34806, a34801, a34795, trivial, trivial, trivial, a34793, trivial⟩

theorem a34809 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0870.g34809 ⟨a34808, a34788, a34771, a34752, a34743, trivial, a34742, trivial⟩

theorem a34810 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0870.g34810 ⟨a34809, a34727, a34656, trivial, trivial⟩

theorem a34811 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0870.g34811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34812 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0870.g34812 ⟨a34811, trivial, trivial, trivial, trivial⟩

theorem a34813 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34813 ⟨trivial, a34812, trivial⟩

theorem a34814 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0870.g34814 ⟨trivial, a34813, trivial, trivial⟩

theorem a34815 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34815 ⟨trivial, trivial, trivial, trivial⟩

theorem a34816 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 111 Block0870.g34816 ⟨trivial, trivial, a34815, trivial, trivial, trivial, trivial, trivial⟩

theorem a34817 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0870.g34817 ⟨a34816, a34814, trivial, trivial, trivial⟩

theorem a34818 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34818 ⟨trivial, a34817, trivial⟩

theorem a34819 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0870.g34819 ⟨a34818, a34810, trivial⟩

theorem a34820 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0870.g34820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34821 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0870.g34821 ⟨trivial, trivial, a34820, trivial⟩

theorem a34822 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34822 ⟨trivial, trivial, trivial, trivial⟩

theorem a34823 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0870.g34823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34824 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0870.g34824 ⟨a34823, trivial, trivial, trivial, trivial⟩

theorem a34825 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0870.g34825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34826 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0870.g34826 ⟨a34825, trivial, trivial, trivial, trivial⟩

theorem a34827 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34827 ⟨trivial, a34826, trivial⟩

theorem a34828 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0870.g34828 ⟨trivial, a34827, trivial, a34824, trivial⟩

theorem a34829 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0870.g34829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34830 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0870.g34830 ⟨a34829, trivial, trivial, trivial⟩

theorem a34831 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34831 ⟨trivial, a34830, trivial⟩

theorem a34832 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0870.g34832 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34833 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0870.g34833 ⟨a34832, a34831, a34828, a34822, trivial⟩

theorem a34834 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0870.g34834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34835 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0870.g34835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34836 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0870.g34836 ⟨a34835, trivial, a34834, trivial, trivial⟩

theorem a34837 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0870.g34837 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34838 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0870.g34838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34839 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0870.g34839 ⟨trivial, trivial, trivial, a34838, trivial, trivial⟩

theorem a34840 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0871.g34840 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34841 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34841 ⟨trivial, a34840, trivial⟩

theorem a34842 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0871.g34842 ⟨trivial, a34841, trivial, trivial, trivial⟩

theorem a34843 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0871.g34843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34844 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0871.g34844 ⟨a34843, trivial, trivial, trivial, trivial, trivial⟩

theorem a34845 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34845 ⟨trivial, a34844, trivial⟩

theorem a34846 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0871.g34846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34847 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 6 Block0871.g34847 ⟨a34846, a34845, a34842, a34839, a34837, trivial, trivial, a34836, trivial⟩

theorem a34848 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0871.g34848 ⟨a34847, a34833, a34821, trivial, trivial⟩

theorem a34849 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34849 ⟨trivial, trivial, trivial, trivial⟩

theorem a34850 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0871.g34850 ⟨trivial, trivial, a34849, trivial⟩

theorem a34851 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34851 ⟨trivial, trivial, trivial, trivial⟩

theorem a34852 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34852 ⟨trivial, a34851, trivial⟩

theorem a34853 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0871.g34853 ⟨trivial, a34852, a34850, trivial⟩

theorem a34854 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0871.g34854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34855 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0871.g34855 ⟨a34854, trivial, trivial, trivial⟩

theorem a34856 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34856 ⟨trivial, a34855, trivial⟩

theorem a34857 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0871.g34857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34858 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0871.g34858 ⟨a34857, a34856, trivial, trivial, trivial⟩

theorem a34859 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34859 ⟨trivial, trivial, trivial, trivial⟩

theorem a34860 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0871.g34860 ⟨a34859, trivial, a34858, trivial⟩

theorem a34861 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34861 ⟨trivial, trivial, trivial, trivial⟩

theorem a34862 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0871.g34862 ⟨trivial, trivial, a34861, trivial⟩

theorem a34863 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34863 ⟨trivial, trivial, trivial, trivial⟩

theorem a34864 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0871.g34864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34865 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0871.g34865 ⟨a34864, trivial, trivial, trivial, trivial⟩

theorem a34866 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0871.g34866 ⟨trivial, trivial, a34865, trivial⟩

theorem a34867 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0871.g34867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34868 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0871.g34868 ⟨a34867, trivial, trivial, trivial, trivial⟩

theorem a34869 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34869 ⟨trivial, a34868, trivial⟩

theorem a34870 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0871.g34870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34871 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0871.g34871 ⟨a34870, a34869, a34866, a34863, trivial⟩

theorem a34872 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0871.g34872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34873 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0871.g34873 ⟨trivial, trivial, trivial, a34872, trivial, trivial⟩

theorem a34874 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34874 ⟨trivial, trivial, trivial, trivial⟩

theorem a34875 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0871.g34875 ⟨trivial, trivial, trivial⟩

theorem a34876 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34876 ⟨trivial, a34875, trivial⟩

theorem a34877 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0871.g34877 ⟨trivial, trivial, trivial⟩

theorem a34878 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0871.g34878 ⟨trivial, a34877, a34876, a34874, trivial⟩

theorem a34879 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0871.g34879 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
