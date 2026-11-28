module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2044
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2045
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2046
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2047
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0509
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0510

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a81760 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2044.g81760 ⟨trivial, trivial, trivial, a81759, trivial⟩

theorem a81761 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2044.g81761 ⟨trivial, a81760, trivial⟩

theorem a81762 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2044.g81762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81763 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2044.g81763 ⟨a81762, a81761, a81758, trivial, trivial, trivial, trivial, a81755, trivial⟩

theorem a81764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2044.g81764 ⟨a81763, a81752, a81746, trivial, trivial⟩

theorem a81765 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2044.g81765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81766 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2044.g81766 ⟨trivial, a81765, trivial⟩

theorem a81767 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2044.g81767 ⟨a81766, a81764, trivial⟩

theorem a81768 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2044.g81768 ⟨trivial, trivial, trivial, trivial⟩

theorem a81769 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2044.g81769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81770 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2044.g81770 ⟨a81769, a81768, trivial, trivial, trivial⟩

theorem a81771 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2044.g81771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81772 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2044.g81772 ⟨trivial, trivial, trivial, a81771, trivial⟩

theorem a81773 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2044.g81773 ⟨trivial, a81772, trivial⟩

theorem a81774 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2044.g81774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81775 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2044.g81775 ⟨a81774, a81773, trivial, trivial, trivial, trivial⟩

theorem a81776 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2044.g81776 ⟨trivial, a81775, trivial⟩

theorem a81777 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2044.g81777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81778 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2044.g81778 ⟨a81777, a81776, trivial, trivial, trivial, trivial, a81770, trivial⟩

theorem a81779 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2044.g81779 ⟨a81778, a81767, trivial, trivial⟩

theorem a81780 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2044.g81780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81781 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2044.g81781 ⟨trivial, a81780, trivial⟩

theorem a81782 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2044.g81782 ⟨trivial, a81781, trivial, trivial, trivial⟩

theorem a81783 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2044.g81783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81784 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2044.g81784 ⟨trivial, a81783, trivial⟩

theorem a81785 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2044.g81785 ⟨trivial, a81784, trivial, trivial, trivial⟩

theorem a81786 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2044.g81786 ⟨trivial, a81785, trivial⟩

theorem a81787 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2044.g81787 ⟨trivial, a81786, trivial, trivial, a81782, trivial⟩

theorem a81788 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2044.g81788 ⟨a81787, a81779, trivial⟩

theorem a81789 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2044.g81789 ⟨a81788, trivial⟩

theorem a81790 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2044.g81790 ⟨a81789, a81744, a81544, trivial⟩

theorem a81791 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2044.g81791 ⟨a81790, trivial⟩

theorem a81792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2044.g81792 ⟨a81791, trivial⟩

theorem a81793 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2044.g81793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81794 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2044.g81794 ⟨a81793, trivial, trivial⟩

theorem a81795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2044.g81795 ⟨trivial, trivial, a81794, trivial⟩

theorem a81796 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2044.g81796 ⟨trivial, trivial, trivial⟩

theorem a81797 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2044.g81797 ⟨trivial, trivial, trivial, trivial⟩

theorem a81798 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2044.g81798 ⟨trivial, a81797, trivial⟩

theorem a81799 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2044.g81799 ⟨trivial, a81798, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2045.g81800 ⟨a81799, a81796, trivial, trivial⟩

theorem a81801 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81801 ⟨trivial, a81800, trivial⟩

theorem a81802 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2045.g81802 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81803 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81803 ⟨trivial, a81802, trivial⟩

theorem a81804 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2045.g81804 ⟨trivial, a81803, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81805 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2045.g81805 ⟨a81804, a81801, trivial, trivial⟩

theorem a81806 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2045.g81806 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81807 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2045.g81807 ⟨a81806, a81805, trivial⟩

theorem a81808 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81808 ⟨trivial, a81807, trivial⟩

theorem a81809 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2045.g81809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81810 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2045.g81810 ⟨trivial, trivial, trivial, trivial⟩

theorem a81811 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81811 ⟨trivial, a81810, trivial⟩

theorem a81812 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2045.g81812 ⟨trivial, a81811, trivial, trivial, trivial⟩

theorem a81813 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2045.g81813 ⟨trivial, trivial, a81812, trivial⟩

theorem a81814 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81814 ⟨trivial, a81813, trivial⟩

theorem a81815 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2045.g81815 ⟨trivial, a81814, trivial, trivial, trivial, trivial, trivial, trivial, a81809, trivial⟩

theorem a81816 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2045.g81816 ⟨a81815, a81808, trivial, trivial, a81795, trivial⟩

theorem a81817 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2045.g81817 ⟨a81816, trivial, trivial⟩

theorem a81818 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2045.g81818 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81819 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2045.g81819 ⟨a81818, trivial, trivial⟩

theorem a81820 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2045.g81820 ⟨trivial, trivial, trivial⟩

theorem a81821 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2045.g81821 ⟨trivial, trivial, trivial, a81820, trivial⟩

theorem a81822 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2045.g81822 ⟨trivial, trivial, a81821, trivial⟩

theorem a81823 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2045.g81823 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81824 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81824 ⟨trivial, a81823, trivial⟩

theorem a81825 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81825 ⟨trivial, a81824, trivial⟩

theorem a81826 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2045.g81826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81827 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2045.g81827 ⟨a81826, a81825, trivial, trivial, trivial, trivial, a81822, trivial⟩

theorem a81828 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2045.g81828 ⟨a81827, a81819, trivial, trivial⟩

theorem a81829 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2045.g81829 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81830 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81830 ⟨trivial, a81829, trivial⟩

theorem a81831 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81831 ⟨trivial, a81830, trivial⟩

theorem a81832 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2045.g81832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81833 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2045.g81833 ⟨a81832, a81831, trivial, trivial, trivial⟩

theorem a81834 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81834 ⟨trivial, a81833, trivial⟩

theorem a81835 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2045.g81835 ⟨trivial, a81834, trivial⟩

theorem a81836 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2045.g81836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81837 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2045.g81837 ⟨trivial, trivial, a81836, trivial⟩

theorem a81838 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2045.g81838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a81837, trivial⟩

theorem a81839 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2045.g81839 ⟨a81838, trivial, trivial, trivial⟩

theorem a81840 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81840 ⟨trivial, a81839, trivial⟩

theorem a81841 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2046.g81841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81842 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81842 ⟨trivial, a81841, trivial⟩

theorem a81843 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81843 ⟨trivial, a81842, trivial⟩

theorem a81844 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2046.g81844 ⟨trivial, a81843, trivial, trivial, trivial⟩

theorem a81845 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2046.g81845 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81846 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81846 ⟨trivial, a81845, trivial⟩

theorem a81847 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81847 ⟨trivial, a81846, trivial⟩

theorem a81848 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2046.g81848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81849 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81849 ⟨trivial, a81848, trivial⟩

theorem a81850 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block2046.g81850 ⟨trivial, a81849, a81847, trivial, trivial, trivial, trivial, a81844, trivial⟩

theorem a81851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2046.g81851 ⟨a81850, a81840, a81835, trivial, trivial, trivial, a81828, trivial⟩

theorem a81852 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2046.g81852 ⟨a81851, trivial, trivial⟩

theorem a81853 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2046.g81853 ⟨trivial, trivial, trivial⟩

theorem a81854 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2046.g81854 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81855 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2046.g81855 ⟨trivial, trivial, a81854, trivial⟩

theorem a81856 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2046.g81856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a81855, trivial⟩

theorem a81857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2046.g81857 ⟨a81856, a81853, trivial, trivial⟩

theorem a81858 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81858 ⟨trivial, a81857, trivial⟩

theorem a81859 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2046.g81859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81860 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81860 ⟨trivial, a81859, trivial⟩

theorem a81861 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2046.g81861 ⟨trivial, a81860, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2046.g81862 ⟨a81861, a81858, trivial, trivial⟩

theorem a81863 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2046.g81863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81864 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2046.g81864 ⟨a81863, trivial, trivial, trivial⟩

theorem a81865 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81865 ⟨trivial, a81864, trivial⟩

theorem a81866 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2046.g81866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81867 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2046.g81867 ⟨a81866, a81865, trivial, trivial⟩

theorem a81868 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81868 ⟨trivial, a81867, trivial⟩

theorem a81869 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2046.g81869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81870 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2046.g81870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a81869, trivial⟩

theorem a81871 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2046.g81871 ⟨a81870, a81868, trivial, trivial, a81862, trivial⟩

theorem a81872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2046.g81872 ⟨a81871, a81852, trivial⟩

theorem a81873 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2046.g81873 ⟨trivial, trivial, trivial⟩

theorem a81874 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2046.g81874 ⟨trivial, a81873, trivial⟩

theorem a81875 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2046.g81875 ⟨a81874, a81872, trivial⟩

theorem a81876 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2046.g81876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81877 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2046.g81877 ⟨a81876, trivial, trivial⟩

theorem a81878 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2046.g81878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81879 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2046.g81879 ⟨a81878, trivial, a81877, trivial⟩

theorem a81880 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2047.g81880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81881 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2047.g81881 ⟨trivial, trivial, a81880, trivial⟩

theorem a81882 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2047.g81882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a81881, trivial⟩

theorem a81883 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2047.g81883 ⟨a81882, trivial, trivial, trivial⟩

theorem a81884 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81884 ⟨trivial, a81883, trivial⟩

theorem a81885 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2047.g81885 ⟨trivial, trivial, trivial, trivial⟩

theorem a81886 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2047.g81886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81887 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81887 ⟨trivial, a81886, trivial⟩

theorem a81888 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2047.g81888 ⟨trivial, a81887, trivial, trivial, trivial, trivial, trivial, a81885, trivial⟩

theorem a81889 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2047.g81889 ⟨a81888, a81884, trivial, trivial⟩

theorem a81890 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2047.g81890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2047.g81891 ⟨a81890, trivial, trivial, trivial⟩

theorem a81892 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81892 ⟨trivial, a81891, trivial⟩

theorem a81893 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2047.g81893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81894 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2047.g81894 ⟨a81893, a81892, trivial, trivial⟩

theorem a81895 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81895 ⟨trivial, a81894, trivial⟩

theorem a81896 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2047.g81896 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81897 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2047.g81897 ⟨trivial, trivial, trivial, trivial, trivial, a81896, trivial⟩

theorem a81898 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2047.g81898 ⟨a81897, a81895, a81889, trivial⟩

theorem a81899 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81899 ⟨trivial, a81898, trivial⟩

theorem a81900 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2047.g81900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81901 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2047.g81901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81902 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2047.g81902 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81903 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81903 ⟨trivial, a81902, trivial⟩

theorem a81904 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2047.g81904 ⟨trivial, a81903, trivial, a81901, trivial⟩

theorem a81905 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81905 ⟨trivial, a81904, trivial⟩

theorem a81906 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2047.g81906 ⟨trivial, a81905, trivial, trivial, trivial, trivial, trivial, trivial, a81900, trivial⟩

theorem a81907 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2047.g81907 ⟨a81906, a81899, trivial, trivial, trivial, a81879, trivial⟩

theorem a81908 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2047.g81908 ⟨a81907, a81875, trivial, trivial⟩

theorem a81909 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2047.g81909 ⟨trivial, trivial, trivial⟩

theorem a81910 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81910 ⟨trivial, a81909, trivial⟩

theorem a81911 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2047.g81911 ⟨trivial, a81910, trivial, trivial⟩

theorem a81912 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2047.g81912 ⟨a81911, trivial⟩

theorem a81913 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2047.g81913 ⟨a81912, a81908, trivial⟩

theorem a81914 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2047.g81914 ⟨trivial, trivial, trivial, trivial⟩

theorem a81915 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2047.g81915 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81916 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81916 ⟨trivial, a81915, trivial⟩

theorem a81917 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2047.g81917 ⟨trivial, a81916, trivial⟩

theorem a81918 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2047.g81918 ⟨trivial, trivial, a81917, trivial, trivial, trivial, a81914, trivial⟩

theorem a81919 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2047.g81919 ⟨a81918, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
