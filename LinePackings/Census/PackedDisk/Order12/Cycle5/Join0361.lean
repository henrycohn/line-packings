module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1444
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1445
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1446
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1447
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0360

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a57760 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57760 ⟨trivial, a57759, trivial⟩

theorem a57761 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1444.g57761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57762 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1444.g57762 ⟨a57761, a57760, trivial, trivial, trivial, a57758, trivial⟩

theorem a57763 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1444.g57763 ⟨a57762, trivial, trivial⟩

theorem a57764 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1444.g57764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1444.g57765 ⟨a57764, a57763, trivial⟩

theorem a57766 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57766 ⟨trivial, a57765, trivial⟩

theorem a57767 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1444.g57767 ⟨trivial, trivial, trivial⟩

theorem a57768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57768 ⟨trivial, a57767, trivial⟩

theorem a57769 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1444.g57769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57770 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1444.g57770 ⟨a57769, a57768, trivial, trivial⟩

theorem a57771 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1444.g57771 ⟨trivial, trivial, a57770, trivial⟩

theorem a57772 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57772 ⟨trivial, a57771, trivial⟩

theorem a57773 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1444.g57773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57774 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1444.g57774 ⟨a57773, a57772, trivial, trivial, trivial, trivial, trivial⟩

theorem a57775 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1444.g57775 ⟨a57774, a57766, trivial, trivial⟩

theorem a57776 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57776 ⟨trivial, a57775, trivial⟩

theorem a57777 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1444.g57777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57778 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57778 ⟨trivial, a57777, trivial⟩

theorem a57779 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1444.g57779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57780 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1444.g57780 ⟨a57779, a57778, trivial, trivial, trivial, trivial⟩

theorem a57781 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1444.g57781 ⟨trivial, trivial, trivial⟩

theorem a57782 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1444.g57782 ⟨trivial, trivial, trivial⟩

theorem a57783 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57783 ⟨trivial, a57782, trivial⟩

theorem a57784 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1444.g57784 ⟨trivial, a57783, a57781, trivial⟩

theorem a57785 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1444.g57785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57786 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1444.g57786 ⟨a57785, a57784, trivial, trivial⟩

theorem a57787 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1444.g57787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57788 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1444.g57788 ⟨a57787, trivial, a57786, trivial⟩

theorem a57789 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57789 ⟨trivial, a57788, trivial⟩

theorem a57790 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1444.g57790 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57791 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1444.g57791 ⟨trivial, trivial, trivial, a57790, trivial⟩

theorem a57792 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57792 ⟨trivial, a57791, trivial⟩

theorem a57793 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1444.g57793 ⟨trivial, a57792, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57794 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1444.g57794 ⟨a57793, a57789, trivial, trivial, trivial⟩

theorem a57795 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57795 ⟨trivial, a57794, trivial⟩

theorem a57796 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1444.g57796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57797 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1444.g57797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57798 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1444.g57798 ⟨trivial, trivial, trivial, a57797, trivial⟩

theorem a57799 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1444.g57799 ⟨trivial, a57798, trivial⟩

theorem a57800 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1445.g57800 ⟨trivial, a57799, trivial, trivial, trivial, trivial⟩

theorem a57801 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57801 ⟨trivial, a57800, trivial⟩

theorem a57802 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1445.g57802 ⟨trivial, a57801, trivial, trivial, trivial, trivial, trivial, a57796, trivial⟩

theorem a57803 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1445.g57803 ⟨a57802, a57795, trivial, trivial, trivial, trivial, trivial, a57780, trivial⟩

theorem a57804 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1445.g57804 ⟨a57803, a57776, trivial, trivial, trivial, trivial, a57754, trivial⟩

theorem a57805 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1445.g57805 ⟨a57804, a57736, trivial, trivial, a57688, trivial⟩

theorem a57806 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1445.g57806 ⟨a57805, a57616, trivial⟩

theorem a57807 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1445.g57807 ⟨trivial, trivial, trivial, trivial⟩

theorem a57808 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1445.g57808 ⟨a57807, trivial⟩

theorem a57809 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57809 ⟨trivial, a57808, trivial⟩

theorem a57810 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1445.g57810 ⟨a57809, trivial⟩

theorem a57811 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1445.g57811 ⟨a57810, trivial⟩

theorem a57812 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1445.g57812 ⟨trivial, trivial, trivial, trivial⟩

theorem a57813 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57813 ⟨trivial, a57812, trivial⟩

theorem a57814 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1445.g57814 ⟨trivial, a57813, trivial, trivial, trivial, trivial, trivial⟩

theorem a57815 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1445.g57815 ⟨a57814, trivial, trivial, trivial⟩

theorem a57816 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57816 ⟨trivial, a57815, trivial⟩

theorem a57817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57817 ⟨trivial, a57816, trivial⟩

theorem a57818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1445.g57818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57819 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57819 ⟨trivial, a57818, trivial⟩

theorem a57820 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1445.g57820 ⟨trivial, a57819, trivial, trivial⟩

theorem a57821 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57821 ⟨trivial, a57820, trivial⟩

theorem a57822 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57822 ⟨trivial, a57821, trivial⟩

theorem a57823 : GoodAt (mkPar 12 5) tab12 [7, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1445.g57823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57824 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 63 Block1445.g57824 ⟨a57823, a57822, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57825 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1445.g57825 ⟨a57824, trivial, trivial, a57817, trivial⟩

theorem a57826 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1445.g57826 ⟨a57825, trivial, trivial⟩

theorem a57827 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1445.g57827 ⟨trivial, trivial, trivial⟩

theorem a57828 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57828 ⟨trivial, a57827, trivial⟩

theorem a57829 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1445.g57829 ⟨trivial, a57828, trivial, trivial⟩

theorem a57830 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1445.g57830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57831 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1445.g57831 ⟨a57830, trivial, trivial, trivial, a57829, trivial⟩

theorem a57832 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1445.g57832 ⟨a57831, a57826, trivial⟩

theorem a57833 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1445.g57833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1445.g57834 ⟨a57833, trivial, trivial, trivial⟩

theorem a57835 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1445.g57835 ⟨trivial, a57834, trivial⟩

theorem a57836 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1445.g57836 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57837 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1445.g57837 ⟨a57836, a57835, trivial⟩

theorem a57838 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1445.g57838 ⟨trivial, trivial, trivial⟩

theorem a57839 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1445.g57839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57840 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1446.g57840 ⟨a57839, a57838, trivial⟩

theorem a57841 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57841 ⟨trivial, a57840, trivial⟩

theorem a57842 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1446.g57842 ⟨trivial, trivial, trivial, trivial⟩

theorem a57843 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57843 ⟨trivial, a57842, trivial⟩

theorem a57844 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1446.g57844 ⟨trivial, a57843, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1446.g57845 ⟨a57844, a57841, trivial, trivial, a57837, trivial⟩

theorem a57846 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1446.g57846 ⟨a57845, trivial, trivial⟩

theorem a57847 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1446.g57847 ⟨trivial, trivial, trivial⟩

theorem a57848 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57848 ⟨trivial, a57847, trivial⟩

theorem a57849 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57849 ⟨trivial, a57848, trivial⟩

theorem a57850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1446.g57850 ⟨trivial, a57849, trivial, trivial⟩

theorem a57851 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1446.g57851 ⟨trivial, trivial, trivial⟩

theorem a57852 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57852 ⟨trivial, a57851, trivial⟩

theorem a57853 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1446.g57853 ⟨trivial, a57852, trivial, trivial⟩

theorem a57854 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57854 ⟨trivial, a57853, trivial⟩

theorem a57855 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1446.g57855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57856 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1446.g57856 ⟨a57855, a57854, trivial, trivial, a57850, trivial⟩

theorem a57857 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1446.g57857 ⟨a57856, a57846, trivial⟩

theorem a57858 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57858 ⟨trivial, a57857, trivial⟩

theorem a57859 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1446.g57859 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57860 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1446.g57860 ⟨a57859, trivial, trivial⟩

theorem a57861 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1446.g57861 ⟨trivial, trivial, a57860, trivial⟩

theorem a57862 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1446.g57862 ⟨trivial, trivial, trivial, trivial⟩

theorem a57863 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57863 ⟨trivial, a57862, trivial⟩

theorem a57864 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1446.g57864 ⟨a57863, trivial⟩

theorem a57865 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1446.g57865 ⟨trivial, trivial, trivial, trivial⟩

theorem a57866 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1446.g57866 ⟨a57865, trivial⟩

theorem a57867 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1446.g57867 ⟨a57866, trivial⟩

theorem a57868 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1446.g57868 ⟨trivial, a57867, a57864, trivial⟩

theorem a57869 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1446.g57869 ⟨trivial, trivial, a57868, trivial⟩

theorem a57870 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1446.g57870 ⟨trivial, trivial, trivial⟩

theorem a57871 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57871 ⟨trivial, a57870, trivial⟩

theorem a57872 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1446.g57872 ⟨trivial, a57871, trivial, trivial⟩

theorem a57873 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1446.g57873 ⟨trivial, a57872, trivial⟩

theorem a57874 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1446.g57874 ⟨trivial, trivial, a57873, trivial⟩

theorem a57875 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1446.g57875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57876 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1446.g57876 ⟨a57875, trivial, trivial, trivial, trivial⟩

theorem a57877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1446.g57877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57878 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1446.g57878 ⟨a57877, a57876, trivial⟩

theorem a57879 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1446.g57879 ⟨trivial, trivial, trivial, trivial⟩

theorem a57880 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1447.g57880 ⟨trivial, trivial, trivial, trivial, a57879, trivial⟩

theorem a57881 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1447.g57881 ⟨a57880, a57878, trivial⟩

theorem a57882 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57882 ⟨trivial, a57881, trivial⟩

theorem a57883 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1447.g57883 ⟨trivial, trivial, trivial⟩

theorem a57884 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57884 ⟨trivial, a57883, trivial⟩

theorem a57885 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1447.g57885 ⟨trivial, trivial, trivial, trivial⟩

theorem a57886 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57886 ⟨trivial, a57885, trivial⟩

theorem a57887 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1447.g57887 ⟨trivial, a57886, trivial, trivial, trivial, a57884, trivial⟩

theorem a57888 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1447.g57888 ⟨a57887, a57882, trivial, trivial⟩

theorem a57889 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1447.g57889 ⟨trivial, trivial, trivial⟩

theorem a57890 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57890 ⟨trivial, a57889, trivial⟩

theorem a57891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1447.g57891 ⟨trivial, a57890, trivial, trivial⟩

theorem a57892 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57892 ⟨trivial, a57891, trivial⟩

theorem a57893 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1447.g57893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57894 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1447.g57894 ⟨trivial, trivial, trivial, trivial, trivial, a57893, trivial⟩

theorem a57895 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1447.g57895 ⟨a57894, a57892, a57888, trivial⟩

theorem a57896 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57896 ⟨trivial, a57895, trivial⟩

theorem a57897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1447.g57897 ⟨trivial, trivial, trivial⟩

theorem a57898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57898 ⟨trivial, a57897, trivial⟩

theorem a57899 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1447.g57899 ⟨trivial, a57898, trivial, trivial⟩

theorem a57900 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1447.g57900 ⟨trivial, trivial, trivial, a57899, trivial⟩

theorem a57901 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1447.g57901 ⟨trivial, trivial, trivial, trivial⟩

theorem a57902 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1447.g57902 ⟨trivial, trivial, a57901, trivial⟩

theorem a57903 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1447.g57903 ⟨trivial, trivial, trivial⟩

theorem a57904 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57904 ⟨trivial, a57903, trivial⟩

theorem a57905 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57905 ⟨trivial, a57904, trivial⟩

theorem a57906 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1447.g57906 ⟨trivial, a57905, trivial, trivial, trivial⟩

theorem a57907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1447.g57907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57908 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57908 ⟨trivial, a57907, trivial⟩

theorem a57909 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1447.g57909 ⟨trivial, a57908, trivial, a57906, trivial⟩

theorem a57910 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1447.g57910 ⟨trivial, a57909, trivial⟩

theorem a57911 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1447.g57911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57912 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1447.g57912 ⟨a57911, a57910, a57902, trivial, trivial, trivial, trivial, a57900, trivial⟩

theorem a57913 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1447.g57913 ⟨a57912, a57896, a57874, a57869, trivial, trivial, a57861, trivial⟩

theorem a57914 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1447.g57914 ⟨a57913, a57858, trivial, trivial, a57832, trivial⟩

theorem a57915 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1447.g57915 ⟨a57914, trivial, trivial⟩

theorem a57916 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1447.g57916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57917 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1447.g57917 ⟨a57916, trivial, trivial⟩

theorem a57918 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1447.g57918 ⟨trivial, trivial, a57917, trivial⟩

theorem a57919 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1447.g57919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
