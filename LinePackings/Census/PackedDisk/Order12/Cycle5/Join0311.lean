module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1244
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1245
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1246
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1247
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0310

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a49760 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1244.g49760 ⟨trivial, a49759, trivial, trivial, trivial⟩

theorem a49761 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49761 ⟨trivial, a49760, trivial⟩

theorem a49762 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1244.g49762 ⟨a49761, trivial⟩

theorem a49763 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1244.g49763 ⟨a49762, a49757, trivial, trivial⟩

theorem a49764 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1244.g49764 ⟨a49763, trivial⟩

theorem a49765 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1244.g49765 ⟨a49764, trivial⟩

theorem a49766 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1244.g49766 ⟨trivial, trivial, trivial, trivial⟩

theorem a49767 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49767 ⟨trivial, a49766, trivial⟩

theorem a49768 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1244.g49768 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49769 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49769 ⟨trivial, a49768, trivial⟩

theorem a49770 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1244.g49770 ⟨trivial, a49769, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49771 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1244.g49771 ⟨a49770, a49767, trivial, trivial, trivial, trivial⟩

theorem a49772 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1244.g49772 ⟨a49771, trivial, trivial, trivial⟩

theorem a49773 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1244.g49773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49774 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1244.g49774 ⟨a49773, trivial, trivial, trivial, trivial, trivial⟩

theorem a49775 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1244.g49775 ⟨a49774, a49772, trivial⟩

theorem a49776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1244.g49776 ⟨trivial, trivial, trivial, trivial⟩

theorem a49777 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1244.g49777 ⟨trivial, trivial, trivial, trivial⟩

theorem a49778 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49778 ⟨trivial, a49777, trivial⟩

theorem a49779 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1244.g49779 ⟨trivial, a49778, trivial, trivial, trivial⟩

theorem a49780 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49780 ⟨trivial, a49779, trivial⟩

theorem a49781 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49781 ⟨trivial, a49780, trivial⟩

theorem a49782 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1244.g49782 ⟨trivial, trivial, trivial, trivial⟩

theorem a49783 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49783 ⟨trivial, a49782, trivial⟩

theorem a49784 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1244.g49784 ⟨trivial, a49783, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49785 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1244.g49785 ⟨a49784, a49781, trivial, trivial, a49776, trivial⟩

theorem a49786 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1244.g49786 ⟨a49785, a49775, trivial⟩

theorem a49787 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49787 ⟨trivial, a49786, trivial⟩

theorem a49788 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1244.g49788 ⟨trivial, trivial, trivial⟩

theorem a49789 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1244.g49789 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49790 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1244.g49790 ⟨a49789, a49788, trivial⟩

theorem a49791 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1244.g49791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1244.g49792 ⟨a49791, trivial, trivial, trivial⟩

theorem a49793 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49793 ⟨trivial, a49792, trivial⟩

theorem a49794 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1244.g49794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49795 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1244.g49795 ⟨a49794, trivial, trivial, trivial⟩

theorem a49796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49796 ⟨trivial, a49795, trivial⟩

theorem a49797 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49797 ⟨trivial, a49796, trivial⟩

theorem a49798 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1244.g49798 ⟨trivial, trivial, trivial, trivial⟩

theorem a49799 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1244.g49799 ⟨trivial, a49798, trivial⟩

theorem a49800 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1245.g49800 ⟨trivial, a49799, trivial, trivial, trivial, trivial, trivial⟩

theorem a49801 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1245.g49801 ⟨a49800, a49797, a49793, trivial⟩

theorem a49802 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1245.g49802 ⟨trivial, a49801, trivial⟩

theorem a49803 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1245.g49803 ⟨trivial, trivial, trivial, trivial⟩

theorem a49804 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1245.g49804 ⟨trivial, trivial, trivial, trivial⟩

theorem a49805 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1245.g49805 ⟨trivial, a49804, trivial⟩

theorem a49806 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1245.g49806 ⟨trivial, a49805, trivial, a49803, trivial⟩

theorem a49807 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1245.g49807 ⟨a49806, trivial⟩

theorem a49808 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1245.g49808 ⟨trivial, a49807, trivial, trivial, trivial, trivial, trivial⟩

theorem a49809 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1245.g49809 ⟨a49808, a49802, trivial, trivial, a49790, trivial⟩

theorem a49810 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1245.g49810 ⟨a49809, a49787, trivial, trivial⟩

theorem a49811 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1245.g49811 ⟨a49810, a49765, trivial⟩

theorem a49812 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1245.g49812 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49813 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1245.g49813 ⟨trivial, trivial, a49812, trivial⟩

theorem a49814 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1245.g49814 ⟨a49813, trivial⟩

theorem a49815 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1245.g49815 ⟨trivial, a49814, trivial, trivial, trivial, trivial⟩

theorem a49816 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1245.g49816 ⟨a49815, trivial, trivial, trivial⟩

theorem a49817 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1245.g49817 ⟨a49816, trivial, trivial⟩

theorem a49818 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1245.g49818 ⟨trivial, a49817, trivial⟩

theorem a49819 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1245.g49819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49820 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1245.g49820 ⟨a49819, trivial, trivial, trivial⟩

theorem a49821 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1245.g49821 ⟨a49820, a49818, trivial⟩

theorem a49822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1245.g49822 ⟨trivial, trivial, trivial, trivial⟩

theorem a49823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1245.g49823 ⟨trivial, a49822, trivial⟩

theorem a49824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1245.g49824 ⟨trivial, trivial, a49823, trivial⟩

theorem a49825 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1245.g49825 ⟨trivial, trivial, trivial, trivial⟩

theorem a49826 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1245.g49826 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49827 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1245.g49827 ⟨a49826, trivial, trivial, trivial⟩

theorem a49828 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1245.g49828 ⟨trivial, a49827, trivial⟩

theorem a49829 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1245.g49829 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49830 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1245.g49830 ⟨a49829, a49828, trivial⟩

theorem a49831 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1245.g49831 ⟨trivial, a49830, trivial⟩

theorem a49832 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1245.g49832 ⟨trivial, trivial, trivial, trivial⟩

theorem a49833 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1245.g49833 ⟨trivial, a49832, trivial⟩

theorem a49834 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1245.g49834 ⟨trivial, a49833, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49835 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1245.g49835 ⟨a49834, a49831, a49825, trivial, trivial, a49824, trivial⟩

theorem a49836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1245.g49836 ⟨a49835, a49821, trivial⟩

theorem a49837 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1245.g49837 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49838 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1245.g49838 ⟨a49837, trivial, trivial, trivial⟩

theorem a49839 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1245.g49839 ⟨a49838, trivial, trivial⟩

theorem a49840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49840 ⟨trivial, a49839, trivial⟩

theorem a49841 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1246.g49841 ⟨trivial, trivial, trivial⟩

theorem a49842 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49842 ⟨trivial, a49841, trivial⟩

theorem a49843 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1246.g49843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49844 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1246.g49844 ⟨a49843, a49842, trivial, trivial, trivial⟩

theorem a49845 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1246.g49845 ⟨a49844, a49840, trivial⟩

theorem a49846 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1246.g49846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49847 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1246.g49847 ⟨a49846, trivial, trivial, trivial, trivial⟩

theorem a49848 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1246.g49848 ⟨a49847, trivial, trivial, trivial⟩

theorem a49849 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1246.g49849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49850 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1246.g49850 ⟨a49849, trivial, trivial, trivial, trivial, trivial⟩

theorem a49851 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1246.g49851 ⟨a49850, a49848, trivial⟩

theorem a49852 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1246.g49852 ⟨trivial, trivial, trivial, trivial⟩

theorem a49853 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1246.g49853 ⟨trivial, trivial, trivial⟩

theorem a49854 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49854 ⟨trivial, a49853, trivial⟩

theorem a49855 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1246.g49855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49856 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1246.g49856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a49855, trivial⟩

theorem a49857 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1246.g49857 ⟨a49856, a49854, trivial, trivial, a49852, trivial⟩

theorem a49858 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1246.g49858 ⟨a49857, a49851, trivial⟩

theorem a49859 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49859 ⟨trivial, a49858, trivial⟩

theorem a49860 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1246.g49860 ⟨trivial, trivial, trivial⟩

theorem a49861 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1246.g49861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49862 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1246.g49862 ⟨a49861, trivial, a49860, trivial⟩

theorem a49863 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1246.g49863 ⟨trivial, trivial, trivial, trivial⟩

theorem a49864 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49864 ⟨trivial, a49863, trivial⟩

theorem a49865 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1246.g49865 ⟨trivial, trivial, trivial⟩

theorem a49866 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49866 ⟨trivial, a49865, trivial⟩

theorem a49867 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1246.g49867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49868 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1246.g49868 ⟨a49867, a49866, a49864, trivial⟩

theorem a49869 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49869 ⟨trivial, a49868, trivial⟩

theorem a49870 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1246.g49870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49871 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49871 ⟨trivial, a49870, trivial⟩

theorem a49872 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1246.g49872 ⟨trivial, a49871, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49873 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1246.g49873 ⟨a49872, a49869, trivial, trivial, trivial, a49862, trivial⟩

theorem a49874 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1246.g49874 ⟨a49873, a49859, a49845, trivial⟩

theorem a49875 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1246.g49875 ⟨trivial, trivial, trivial, trivial⟩

theorem a49876 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49876 ⟨trivial, a49875, trivial⟩

theorem a49877 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1246.g49877 ⟨a49876, a49874, trivial⟩

theorem a49878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1246.g49878 ⟨trivial, trivial, trivial, trivial⟩

theorem a49879 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1246.g49879 ⟨trivial, a49878, trivial⟩

theorem a49880 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1247.g49880 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49881 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1247.g49881 ⟨a49880, a49879, trivial⟩

theorem a49882 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1247.g49882 ⟨trivial, a49881, trivial⟩

theorem a49883 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1247.g49883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49884 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1247.g49884 ⟨a49883, a49882, trivial, trivial⟩

theorem a49885 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1247.g49885 ⟨trivial, trivial, trivial, trivial⟩

theorem a49886 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1247.g49886 ⟨trivial, trivial, trivial, trivial⟩

theorem a49887 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1247.g49887 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49888 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1247.g49888 ⟨a49887, trivial, trivial, trivial⟩

theorem a49889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1247.g49889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49890 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1247.g49890 ⟨a49889, a49888, trivial⟩

theorem a49891 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1247.g49891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49892 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1247.g49892 ⟨a49891, trivial, a49890, trivial⟩

theorem a49893 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1247.g49893 ⟨trivial, a49892, trivial⟩

theorem a49894 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1247.g49894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49895 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1247.g49895 ⟨trivial, a49894, trivial⟩

theorem a49896 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1247.g49896 ⟨trivial, a49895, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49897 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1247.g49897 ⟨a49896, a49893, trivial, a49886, trivial⟩

theorem a49898 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1247.g49898 ⟨trivial, a49897, trivial⟩

theorem a49899 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1247.g49899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49900 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1247.g49900 ⟨trivial, trivial, trivial, trivial⟩

theorem a49901 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1247.g49901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49902 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1247.g49902 ⟨trivial, a49901, trivial⟩

theorem a49903 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1247.g49903 ⟨trivial, a49902, trivial, trivial, trivial, trivial⟩

theorem a49904 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1247.g49904 ⟨trivial, a49903, trivial⟩

theorem a49905 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 86 Block1247.g49905 ⟨trivial, a49904, trivial, a49900, trivial, trivial, a49899, trivial⟩

theorem a49906 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1247.g49906 ⟨a49905, a49898, a49885, trivial, trivial, a49884, trivial⟩

theorem a49907 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1247.g49907 ⟨a49906, a49877, trivial, trivial, a49836, trivial⟩

theorem a49908 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1247.g49908 ⟨a49907, a49811, trivial⟩

theorem a49909 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1247.g49909 ⟨trivial, trivial, trivial, trivial⟩

theorem a49910 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1247.g49910 ⟨trivial, a49909, trivial⟩

theorem a49911 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1247.g49911 ⟨a49910, trivial⟩

theorem a49912 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1247.g49912 ⟨a49911, trivial, trivial, trivial⟩

theorem a49913 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1247.g49913 ⟨a49912, trivial, trivial⟩

theorem a49914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1247.g49914 ⟨a49913, trivial⟩

theorem a49915 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1247.g49915 ⟨trivial, trivial, trivial⟩

theorem a49916 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1247.g49916 ⟨trivial, trivial, trivial⟩

theorem a49917 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1247.g49917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49918 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1247.g49918 ⟨a49917, a49916, trivial⟩

theorem a49919 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1247.g49919 ⟨trivial, a49918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
