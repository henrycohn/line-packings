module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0868
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0869
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0870
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0871
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0216

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a34720 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0868.g34720 ⟨trivial, a34719, trivial, trivial, trivial, trivial⟩

theorem a34721 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34721 ⟨trivial, a34720, trivial⟩

theorem a34722 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0868.g34722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34723 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0868.g34723 ⟨a34722, a34721, a34717, trivial, trivial, trivial, trivial, a34712, trivial⟩

theorem a34724 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0868.g34724 ⟨a34723, a34707, a34685, trivial, trivial, a34672, trivial⟩

theorem a34725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0868.g34725 ⟨a34724, a34637, a34562, trivial⟩

theorem a34726 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0868.g34726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34727 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0868.g34727 ⟨a34726, trivial, trivial, trivial⟩

theorem a34728 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34728 ⟨trivial, a34727, trivial⟩

theorem a34729 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34729 ⟨trivial, a34728, trivial⟩

theorem a34730 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0868.g34730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34731 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0868.g34731 ⟨a34730, a34729, trivial, trivial⟩

theorem a34732 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0868.g34732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34733 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0868.g34733 ⟨a34732, trivial, trivial, trivial⟩

theorem a34734 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0868.g34734 ⟨a34733, trivial⟩

theorem a34735 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34735 ⟨trivial, a34734, trivial⟩

theorem a34736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0868.g34736 ⟨trivial, a34735, trivial, trivial⟩

theorem a34737 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0868.g34737 ⟨a34736, trivial⟩

theorem a34738 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34739 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0868.g34739 ⟨trivial, trivial, trivial, trivial, trivial, a34738, trivial⟩

theorem a34740 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0868.g34740 ⟨a34739, a34737, a34731, trivial⟩

theorem a34741 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34741 ⟨trivial, a34740, trivial⟩

theorem a34742 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0868.g34742 ⟨a34741, a34725, trivial⟩

theorem a34743 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0868.g34743 ⟨trivial, trivial, trivial, trivial⟩

theorem a34744 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0868.g34744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34745 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0868.g34745 ⟨a34744, trivial, trivial, trivial⟩

theorem a34746 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34746 ⟨trivial, a34745, trivial⟩

theorem a34747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0868.g34747 ⟨trivial, a34746, trivial, a34743, trivial⟩

theorem a34748 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0868.g34748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34749 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0868.g34749 ⟨a34748, trivial, trivial, trivial⟩

theorem a34750 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34750 ⟨trivial, a34749, trivial⟩

theorem a34751 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0868.g34751 ⟨trivial, a34750, a34747, trivial⟩

theorem a34752 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0868.g34752 ⟨trivial, trivial, trivial, trivial⟩

theorem a34753 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34754 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0868.g34754 ⟨trivial, trivial, trivial, a34753, trivial⟩

theorem a34755 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0868.g34755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34756 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0868.g34756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34757 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0868.g34757 ⟨a34756, trivial, trivial, trivial⟩

theorem a34758 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0868.g34758 ⟨trivial, a34757, trivial⟩

theorem a34759 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0868.g34759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34760 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0869.g34760 ⟨a34759, a34758, a34755, a34754, trivial, trivial, trivial, a34752, trivial⟩

theorem a34761 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0869.g34761 ⟨a34760, a34751, trivial, trivial⟩

theorem a34762 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0869.g34762 ⟨trivial, trivial, trivial, trivial⟩

theorem a34763 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34763 ⟨trivial, a34762, trivial⟩

theorem a34764 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34764 ⟨trivial, a34763, trivial⟩

theorem a34765 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0869.g34765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0869.g34766 ⟨a34765, a34764, trivial, trivial⟩

theorem a34767 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0869.g34767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34768 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0869.g34768 ⟨a34767, trivial, trivial, trivial⟩

theorem a34769 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34769 ⟨trivial, a34768, trivial⟩

theorem a34770 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34770 ⟨trivial, a34769, trivial⟩

theorem a34771 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0869.g34771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34772 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0869.g34772 ⟨a34771, a34770, trivial, trivial⟩

theorem a34773 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34773 ⟨trivial, a34772, trivial⟩

theorem a34774 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0869.g34774 ⟨trivial, a34773, trivial, a34766, trivial⟩

theorem a34775 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0869.g34775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34776 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0869.g34776 ⟨a34775, trivial, trivial, trivial⟩

theorem a34777 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0869.g34777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34778 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0869.g34778 ⟨a34777, trivial, trivial, trivial⟩

theorem a34779 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34779 ⟨trivial, a34778, trivial⟩

theorem a34780 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0869.g34780 ⟨trivial, a34779, trivial, a34776, trivial⟩

theorem a34781 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0869.g34781 ⟨trivial, trivial, trivial, trivial⟩

theorem a34782 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34782 ⟨trivial, a34781, trivial⟩

theorem a34783 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0869.g34783 ⟨trivial, a34782, a34780, trivial⟩

theorem a34784 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0869.g34784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34785 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0869.g34785 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34786 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0869.g34786 ⟨trivial, trivial, trivial, a34785, trivial⟩

theorem a34787 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0869.g34787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34788 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0869.g34788 ⟨trivial, trivial, trivial, trivial⟩

theorem a34789 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34789 ⟨trivial, a34788, trivial⟩

theorem a34790 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0869.g34790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34791 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0869.g34791 ⟨a34790, a34789, a34787, a34786, trivial, trivial, trivial, a34784, trivial⟩

theorem a34792 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0869.g34792 ⟨a34791, a34783, trivial, trivial⟩

theorem a34793 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34793 ⟨trivial, a34792, trivial⟩

theorem a34794 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0869.g34794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34795 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0869.g34795 ⟨trivial, trivial, trivial, trivial⟩

theorem a34796 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0869.g34796 ⟨trivial, a34795, trivial⟩

theorem a34797 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0869.g34797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34798 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0869.g34798 ⟨a34797, a34796, a34794, trivial, trivial⟩

theorem a34799 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0869.g34799 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34800 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0870.g34800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34801 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34801 ⟨trivial, a34800, trivial⟩

theorem a34802 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0870.g34802 ⟨trivial, a34801, trivial, trivial, trivial⟩

theorem a34803 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0870.g34803 ⟨trivial, trivial, trivial⟩

theorem a34804 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0870.g34804 ⟨trivial, a34803, trivial, trivial, trivial⟩

theorem a34805 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34805 ⟨trivial, a34804, trivial⟩

theorem a34806 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0870.g34806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34807 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block0870.g34807 ⟨a34806, a34805, trivial, a34802, a34799, trivial, trivial, a34798, trivial⟩

theorem a34808 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0870.g34808 ⟨a34807, a34793, a34774, a34761, trivial⟩

theorem a34809 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34809 ⟨trivial, trivial, trivial, trivial⟩

theorem a34810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34810 ⟨trivial, trivial, trivial, trivial⟩

theorem a34811 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34811 ⟨trivial, a34810, trivial⟩

theorem a34812 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0870.g34812 ⟨trivial, a34811, a34809, trivial⟩

theorem a34813 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34813 ⟨trivial, trivial, trivial, trivial⟩

theorem a34814 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34814 ⟨trivial, a34813, trivial⟩

theorem a34815 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0870.g34815 ⟨a34814, trivial⟩

theorem a34816 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34816 ⟨trivial, trivial, trivial, trivial⟩

theorem a34817 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0870.g34817 ⟨trivial, trivial, trivial⟩

theorem a34818 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0870.g34818 ⟨trivial, a34817, a34816, trivial⟩

theorem a34819 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0870.g34819 ⟨a34818, a34815, a34812, trivial⟩

theorem a34820 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0870.g34820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34821 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0870.g34821 ⟨a34820, trivial, trivial, trivial⟩

theorem a34822 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0870.g34822 ⟨trivial, trivial, a34821, trivial⟩

theorem a34823 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0870.g34823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34824 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0870.g34824 ⟨a34823, trivial, trivial, trivial⟩

theorem a34825 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34825 ⟨trivial, a34824, trivial⟩

theorem a34826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0870.g34826 ⟨trivial, a34825, a34822, trivial⟩

theorem a34827 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0870.g34827 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34828 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34828 ⟨trivial, a34827, trivial⟩

theorem a34829 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34829 ⟨trivial, trivial, trivial, trivial⟩

theorem a34830 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0870.g34830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34831 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0870.g34831 ⟨a34830, trivial, trivial, a34829, trivial⟩

theorem a34832 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34832 ⟨trivial, trivial, trivial, trivial⟩

theorem a34833 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0870.g34833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34834 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0870.g34834 ⟨trivial, trivial, trivial, trivial⟩

theorem a34835 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34835 ⟨trivial, a34834, trivial⟩

theorem a34836 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0870.g34836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34837 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0870.g34837 ⟨a34836, a34835, a34833, a34832, trivial, trivial, trivial, a34831, trivial⟩

theorem a34838 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0870.g34838 ⟨a34837, a34828, trivial, trivial⟩

theorem a34839 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0870.g34839 ⟨trivial, a34838, trivial⟩

theorem a34840 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0871.g34840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34841 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0871.g34841 ⟨a34840, trivial, trivial, trivial⟩

theorem a34842 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34842 ⟨trivial, trivial, trivial, trivial⟩

theorem a34843 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34843 ⟨trivial, trivial, trivial, trivial⟩

theorem a34844 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34844 ⟨trivial, a34843, trivial⟩

theorem a34845 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0871.g34845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34846 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0871.g34846 ⟨a34845, a34844, trivial, trivial, trivial⟩

theorem a34847 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34847 ⟨trivial, a34846, trivial⟩

theorem a34848 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0871.g34848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34849 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0871.g34849 ⟨a34848, a34847, trivial, a34842, trivial, trivial, trivial, a34841, trivial⟩

theorem a34850 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0871.g34850 ⟨a34849, a34839, a34826, trivial, trivial⟩

theorem a34851 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0871.g34851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34852 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0871.g34852 ⟨a34851, trivial, trivial, trivial⟩

theorem a34853 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0871.g34853 ⟨a34852, trivial⟩

theorem a34854 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34854 ⟨trivial, a34853, trivial⟩

theorem a34855 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0871.g34855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0871.g34856 ⟨a34855, a34854, trivial, trivial⟩

theorem a34857 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0871.g34857 ⟨trivial, trivial, a34856, trivial⟩

theorem a34858 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0871.g34858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34859 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0871.g34859 ⟨a34858, trivial, trivial, trivial⟩

theorem a34860 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0871.g34860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34861 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0871.g34861 ⟨a34860, trivial, trivial, trivial⟩

theorem a34862 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34862 ⟨trivial, a34861, trivial⟩

theorem a34863 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0871.g34863 ⟨trivial, a34862, a34859, trivial⟩

theorem a34864 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0871.g34864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34865 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0871.g34865 ⟨a34864, trivial, trivial, trivial⟩

theorem a34866 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34866 ⟨trivial, a34865, trivial⟩

theorem a34867 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0871.g34867 ⟨trivial, a34866, a34863, trivial⟩

theorem a34868 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0871.g34868 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34869 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34869 ⟨trivial, a34868, trivial⟩

theorem a34870 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34870 ⟨trivial, trivial, trivial, trivial⟩

theorem a34871 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0871.g34871 ⟨trivial, trivial, trivial, a34870, trivial⟩

theorem a34872 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0871.g34872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34873 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0871.g34873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34874 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 94 Block0871.g34874 ⟨a34873, trivial, a34872, trivial, trivial, trivial, trivial, a34871, trivial⟩

theorem a34875 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0871.g34875 ⟨a34874, a34869, trivial, trivial⟩

theorem a34876 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0871.g34876 ⟨trivial, a34875, trivial⟩

theorem a34877 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0871.g34877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34878 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0871.g34878 ⟨trivial, trivial, trivial, trivial⟩

theorem a34879 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0871.g34879 ⟨trivial, trivial, a34878, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
