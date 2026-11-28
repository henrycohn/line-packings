module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1068
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1069
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1070
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1071
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0266

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a42720 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1068.g42720 ⟨a42719, trivial, trivial⟩

theorem a42721 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1068.g42721 ⟨trivial, trivial, trivial, trivial⟩

theorem a42722 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1068.g42722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42723 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1068.g42723 ⟨a42722, trivial, trivial, trivial, trivial, a42721, trivial⟩

theorem a42724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1068.g42724 ⟨a42723, trivial, a42720, trivial⟩

theorem a42725 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42725 ⟨trivial, a42724, trivial⟩

theorem a42726 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1068.g42726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42727 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1068.g42727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42728 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1068.g42728 ⟨a42727, trivial, trivial, trivial, trivial⟩

theorem a42729 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42729 ⟨trivial, a42728, trivial⟩

theorem a42730 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1068.g42730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42731 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1068.g42731 ⟨a42730, a42729, trivial, trivial, trivial, a42726, trivial⟩

theorem a42732 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1068.g42732 ⟨a42731, a42725, trivial, trivial⟩

theorem a42733 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42733 ⟨trivial, a42732, trivial⟩

theorem a42734 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1068.g42734 ⟨trivial, trivial, trivial, trivial⟩

theorem a42735 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42735 ⟨trivial, a42734, trivial⟩

theorem a42736 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1068.g42736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42737 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1068.g42737 ⟨a42736, a42735, trivial, trivial, trivial⟩

theorem a42738 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1068.g42738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42739 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42739 ⟨trivial, a42738, trivial⟩

theorem a42740 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1068.g42740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42741 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1068.g42741 ⟨a42740, a42739, trivial, trivial, trivial⟩

theorem a42742 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42742 ⟨trivial, a42741, trivial⟩

theorem a42743 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1068.g42743 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42744 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42744 ⟨trivial, a42743, trivial⟩

theorem a42745 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1068.g42745 ⟨trivial, a42744, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42746 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1068.g42746 ⟨a42745, a42742, trivial, trivial, trivial, trivial, a42737, trivial⟩

theorem a42747 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1068.g42747 ⟨a42746, a42733, trivial, trivial, a42718, trivial⟩

theorem a42748 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1068.g42748 ⟨a42747, a42705, trivial⟩

theorem a42749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1068.g42749 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42750 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1068.g42750 ⟨a42749, trivial, trivial⟩

theorem a42751 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1068.g42751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42752 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1068.g42752 ⟨a42751, a42750, trivial⟩

theorem a42753 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42753 ⟨trivial, a42752, trivial⟩

theorem a42754 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1068.g42754 ⟨a42753, a42748, trivial⟩

theorem a42755 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1068.g42755 ⟨trivial, trivial, trivial, trivial⟩

theorem a42756 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1068.g42756 ⟨a42755, trivial⟩

theorem a42757 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1068.g42757 ⟨trivial, a42756, trivial⟩

theorem a42758 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1068.g42758 ⟨trivial, a42757, trivial, trivial, trivial⟩

theorem a42759 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1068.g42759 ⟨a42758, trivial, trivial⟩

theorem a42760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42760 ⟨trivial, a42759, trivial⟩

theorem a42761 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42761 ⟨trivial, a42760, trivial⟩

theorem a42762 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1069.g42762 ⟨trivial, trivial, trivial⟩

theorem a42763 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1069.g42763 ⟨trivial, trivial, a42762, trivial⟩

theorem a42764 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1069.g42764 ⟨trivial, trivial, trivial⟩

theorem a42765 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42765 ⟨trivial, a42764, trivial⟩

theorem a42766 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1069.g42766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42767 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1069.g42767 ⟨a42766, a42765, trivial, trivial, a42763, trivial⟩

theorem a42768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1069.g42768 ⟨a42767, a42761, trivial⟩

theorem a42769 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42769 ⟨trivial, a42768, trivial⟩

theorem a42770 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1069.g42770 ⟨trivial, trivial, trivial⟩

theorem a42771 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1069.g42771 ⟨trivial, trivial, trivial⟩

theorem a42772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42772 ⟨trivial, a42771, trivial⟩

theorem a42773 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42773 ⟨trivial, a42772, trivial⟩

theorem a42774 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1069.g42774 ⟨trivial, a42773, trivial, trivial⟩

theorem a42775 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42775 ⟨trivial, a42774, trivial⟩

theorem a42776 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1069.g42776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42777 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1069.g42777 ⟨a42776, a42775, trivial, trivial, trivial, a42770, trivial⟩

theorem a42778 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1069.g42778 ⟨a42777, a42769, trivial, trivial⟩

theorem a42779 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1069.g42779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42780 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1069.g42780 ⟨a42779, trivial, trivial, trivial, trivial, trivial⟩

theorem a42781 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1069.g42781 ⟨a42780, trivial, trivial⟩

theorem a42782 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42782 ⟨trivial, a42781, trivial⟩

theorem a42783 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1069.g42783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42784 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1069.g42784 ⟨a42783, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1069.g42785 ⟨a42784, a42782, trivial, trivial⟩

theorem a42786 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42786 ⟨trivial, a42785, trivial⟩

theorem a42787 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1069.g42787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42788 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1069.g42788 ⟨trivial, trivial, trivial, trivial⟩

theorem a42789 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42789 ⟨trivial, a42788, trivial⟩

theorem a42790 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1069.g42790 ⟨trivial, a42789, trivial, trivial, trivial⟩

theorem a42791 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1069.g42791 ⟨trivial, a42790, trivial⟩

theorem a42792 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1069.g42792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42793 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1069.g42793 ⟨a42792, a42791, trivial, trivial, trivial, trivial, a42787, trivial⟩

theorem a42794 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1069.g42794 ⟨a42793, a42786, trivial, a42778, trivial⟩

theorem a42795 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1069.g42795 ⟨trivial, trivial, trivial⟩

theorem a42796 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1069.g42796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1069.g42797 ⟨a42796, trivial, trivial, trivial⟩

theorem a42798 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1069.g42798 ⟨a42797, a42795, trivial⟩

theorem a42799 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1069.g42799 ⟨trivial, trivial, trivial⟩

theorem a42800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1070.g42800 ⟨trivial, trivial, a42799, trivial⟩

theorem a42801 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1070.g42801 ⟨trivial, trivial, trivial⟩

theorem a42802 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42802 ⟨trivial, a42801, trivial⟩

theorem a42803 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42803 ⟨trivial, a42802, trivial⟩

theorem a42804 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1070.g42804 ⟨trivial, trivial, trivial⟩

theorem a42805 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42805 ⟨trivial, a42804, trivial⟩

theorem a42806 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1070.g42806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42807 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1070.g42807 ⟨a42806, a42805, a42803, trivial, trivial, a42800, trivial⟩

theorem a42808 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1070.g42808 ⟨a42807, a42798, trivial⟩

theorem a42809 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42809 ⟨trivial, a42808, trivial⟩

theorem a42810 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1070.g42810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42811 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1070.g42811 ⟨a42810, trivial, trivial⟩

theorem a42812 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1070.g42812 ⟨trivial, trivial, trivial, trivial⟩

theorem a42813 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1070.g42813 ⟨trivial, trivial, trivial⟩

theorem a42814 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42814 ⟨trivial, a42813, trivial⟩

theorem a42815 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42815 ⟨trivial, a42814, trivial⟩

theorem a42816 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1070.g42816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42817 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1070.g42817 ⟨a42816, a42815, trivial, trivial⟩

theorem a42818 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42818 ⟨trivial, a42817, trivial⟩

theorem a42819 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1070.g42819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42820 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1070.g42820 ⟨a42819, a42818, a42812, trivial, trivial, a42811, trivial⟩

theorem a42821 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1070.g42821 ⟨a42820, a42809, trivial, trivial⟩

theorem a42822 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1070.g42822 ⟨trivial, trivial, trivial⟩

theorem a42823 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1070.g42823 ⟨trivial, trivial, trivial, trivial⟩

theorem a42824 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1070.g42824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42825 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1070.g42825 ⟨a42824, trivial, trivial, trivial, trivial, a42823, trivial⟩

theorem a42826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1070.g42826 ⟨a42825, a42822, trivial⟩

theorem a42827 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42827 ⟨trivial, a42826, trivial⟩

theorem a42828 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1070.g42828 ⟨trivial, trivial, trivial, trivial⟩

theorem a42829 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42829 ⟨trivial, a42828, trivial⟩

theorem a42830 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42830 ⟨trivial, a42829, trivial⟩

theorem a42831 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1070.g42831 ⟨trivial, trivial, trivial, trivial⟩

theorem a42832 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42832 ⟨trivial, a42831, trivial⟩

theorem a42833 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1070.g42833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42834 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block1070.g42834 ⟨a42833, a42832, a42830, trivial, trivial, trivial, trivial⟩

theorem a42835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1070.g42835 ⟨a42834, a42827, trivial, trivial⟩

theorem a42836 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42836 ⟨trivial, a42835, trivial⟩

theorem a42837 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1070.g42837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42838 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1070.g42838 ⟨a42837, trivial, trivial⟩

theorem a42839 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1070.g42839 ⟨trivial, a42838, trivial⟩

theorem a42840 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1071.g42840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42841 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1071.g42841 ⟨a42840, a42839, trivial, trivial, trivial⟩

theorem a42842 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1071.g42842 ⟨trivial, trivial, trivial, trivial⟩

theorem a42843 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42843 ⟨trivial, a42842, trivial⟩

theorem a42844 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1071.g42844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42845 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1071.g42845 ⟨a42844, a42843, trivial, trivial, trivial⟩

theorem a42846 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42846 ⟨trivial, a42845, trivial⟩

theorem a42847 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1071.g42847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42848 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1071.g42848 ⟨a42847, a42846, trivial, trivial, trivial, a42841, trivial⟩

theorem a42849 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1071.g42849 ⟨a42848, a42836, a42821, trivial⟩

theorem a42850 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1071.g42850 ⟨trivial, trivial, trivial, trivial⟩

theorem a42851 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42851 ⟨trivial, a42850, trivial⟩

theorem a42852 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1071.g42852 ⟨a42851, a42849, trivial⟩

theorem a42853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1071.g42853 ⟨trivial, trivial, trivial⟩

theorem a42854 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42854 ⟨trivial, a42853, trivial⟩

theorem a42855 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1071.g42855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42856 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1071.g42856 ⟨a42855, a42854, trivial⟩

theorem a42857 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42857 ⟨trivial, a42856, trivial⟩

theorem a42858 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1071.g42858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42859 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1071.g42859 ⟨a42858, a42857, trivial, trivial, trivial⟩

theorem a42860 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1071.g42860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42861 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42861 ⟨trivial, a42860, trivial⟩

theorem a42862 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1071.g42862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42863 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1071.g42863 ⟨a42862, a42861, trivial, trivial, a42859, trivial⟩

theorem a42864 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1071.g42864 ⟨trivial, trivial, trivial⟩

theorem a42865 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1071.g42865 ⟨trivial, trivial, trivial⟩

theorem a42866 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42866 ⟨trivial, a42865, trivial⟩

theorem a42867 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1071.g42867 ⟨trivial, a42866, trivial, trivial⟩

theorem a42868 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1071.g42868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42869 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1071.g42869 ⟨a42868, a42867, a42864, trivial⟩

theorem a42870 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42870 ⟨trivial, a42869, trivial⟩

theorem a42871 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1071.g42871 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42872 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42872 ⟨trivial, a42871, trivial⟩

theorem a42873 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1071.g42873 ⟨trivial, a42872, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42874 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1071.g42874 ⟨a42873, a42870, trivial, trivial, trivial⟩

theorem a42875 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1071.g42875 ⟨trivial, trivial, trivial⟩

theorem a42876 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1071.g42876 ⟨trivial, a42875, trivial, trivial⟩

theorem a42877 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1071.g42877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42878 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1071.g42878 ⟨a42877, trivial, trivial, trivial⟩

theorem a42879 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1071.g42879 ⟨trivial, a42878, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
