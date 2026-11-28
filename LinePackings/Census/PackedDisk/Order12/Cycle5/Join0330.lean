module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1320
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1321
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1322
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1323
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0329

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a52800 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1320.g52800 ⟨a52799, a52736, trivial⟩

theorem a52801 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1320.g52801 ⟨trivial, trivial, trivial⟩

theorem a52802 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1320.g52802 ⟨a52801, trivial⟩

theorem a52803 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1320.g52803 ⟨trivial, a52802, trivial, trivial⟩

theorem a52804 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52804 ⟨trivial, a52803, trivial⟩

theorem a52805 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1320.g52805 ⟨trivial, trivial, trivial⟩

theorem a52806 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52806 ⟨trivial, a52805, trivial⟩

theorem a52807 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52807 ⟨trivial, a52806, trivial⟩

theorem a52808 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1320.g52808 ⟨trivial, a52807, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52809 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1320.g52809 ⟨a52808, a52804, trivial, trivial, trivial⟩

theorem a52810 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1320.g52810 ⟨a52809, trivial, trivial⟩

theorem a52811 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1320.g52811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52812 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1320.g52812 ⟨a52811, trivial, trivial, trivial, trivial, trivial⟩

theorem a52813 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1320.g52813 ⟨a52812, a52810, trivial⟩

theorem a52814 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1320.g52814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52815 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1320.g52815 ⟨a52814, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52816 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1320.g52816 ⟨a52815, trivial, trivial⟩

theorem a52817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1320.g52817 ⟨trivial, trivial, trivial, trivial⟩

theorem a52818 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1320.g52818 ⟨trivial, trivial, trivial, trivial, a52817, trivial⟩

theorem a52819 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1320.g52819 ⟨a52818, a52816, trivial⟩

theorem a52820 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52820 ⟨trivial, a52819, trivial⟩

theorem a52821 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1320.g52821 ⟨trivial, trivial, trivial, trivial⟩

theorem a52822 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1320.g52822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52823 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1320.g52823 ⟨a52822, trivial, trivial⟩

theorem a52824 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1320.g52824 ⟨trivial, trivial, a52823, trivial⟩

theorem a52825 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52825 ⟨trivial, a52824, trivial⟩

theorem a52826 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1320.g52826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52827 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52827 ⟨trivial, a52826, trivial⟩

theorem a52828 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1320.g52828 ⟨trivial, a52827, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52829 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1320.g52829 ⟨a52828, a52825, trivial, trivial, trivial, a52821, trivial⟩

theorem a52830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1320.g52830 ⟨a52829, a52820, a52813, trivial⟩

theorem a52831 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1320.g52831 ⟨trivial, trivial, trivial⟩

theorem a52832 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52832 ⟨trivial, a52831, trivial⟩

theorem a52833 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52833 ⟨trivial, a52832, trivial⟩

theorem a52834 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1320.g52834 ⟨trivial, trivial, trivial, trivial⟩

theorem a52835 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52835 ⟨trivial, a52834, trivial⟩

theorem a52836 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1320.g52836 ⟨trivial, a52835, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1320.g52837 ⟨a52836, a52833, trivial, trivial, trivial, trivial⟩

theorem a52838 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1320.g52838 ⟨a52837, trivial, trivial⟩

theorem a52839 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1320.g52839 ⟨trivial, a52838, trivial⟩

theorem a52840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1321.g52840 ⟨trivial, trivial, trivial, trivial⟩

theorem a52841 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1321.g52841 ⟨trivial, trivial, trivial⟩

theorem a52842 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1321.g52842 ⟨trivial, a52841, trivial, trivial⟩

theorem a52843 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52843 ⟨trivial, a52842, trivial⟩

theorem a52844 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52844 ⟨trivial, a52843, trivial⟩

theorem a52845 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1321.g52845 ⟨trivial, trivial, trivial, trivial⟩

theorem a52846 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52846 ⟨trivial, a52845, trivial⟩

theorem a52847 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1321.g52847 ⟨trivial, a52846, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52848 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1321.g52848 ⟨a52847, a52844, trivial, trivial, a52840, trivial⟩

theorem a52849 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1321.g52849 ⟨a52848, a52839, trivial⟩

theorem a52850 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52850 ⟨trivial, a52849, trivial⟩

theorem a52851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1321.g52851 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52852 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1321.g52852 ⟨a52851, trivial, trivial⟩

theorem a52853 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1321.g52853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1321.g52854 ⟨a52853, trivial, trivial⟩

theorem a52855 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52855 ⟨trivial, a52854, trivial⟩

theorem a52856 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1321.g52856 ⟨trivial, a52855, a52852, trivial⟩

theorem a52857 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1321.g52857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52858 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1321.g52858 ⟨a52857, trivial, trivial⟩

theorem a52859 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1321.g52859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1321.g52860 ⟨a52859, trivial, trivial⟩

theorem a52861 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52861 ⟨trivial, a52860, trivial⟩

theorem a52862 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1321.g52862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52863 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1321.g52863 ⟨a52862, a52861, a52858, trivial⟩

theorem a52864 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52864 ⟨trivial, a52863, trivial⟩

theorem a52865 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1321.g52865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52866 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1321.g52866 ⟨a52865, a52864, trivial, a52856, trivial⟩

theorem a52867 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1321.g52867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52868 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1321.g52868 ⟨a52867, trivial, trivial, trivial⟩

theorem a52869 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52869 ⟨trivial, a52868, trivial⟩

theorem a52870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1321.g52870 ⟨trivial, a52869, trivial, trivial⟩

theorem a52871 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1321.g52871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52872 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1321.g52872 ⟨a52871, trivial, trivial, trivial⟩

theorem a52873 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1321.g52873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52874 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1321.g52874 ⟨a52873, trivial, trivial, trivial⟩

theorem a52875 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52875 ⟨trivial, a52874, trivial⟩

theorem a52876 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1321.g52876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52877 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1321.g52877 ⟨a52876, a52875, a52872, trivial⟩

theorem a52878 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1321.g52878 ⟨trivial, a52877, trivial⟩

theorem a52879 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1321.g52879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52880 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52880 ⟨trivial, a52879, trivial⟩

theorem a52881 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1322.g52881 ⟨trivial, a52880, trivial, trivial, trivial, trivial, trivial⟩

theorem a52882 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1322.g52882 ⟨a52881, a52878, a52870, trivial⟩

theorem a52883 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52883 ⟨trivial, a52882, trivial⟩

theorem a52884 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1322.g52884 ⟨trivial, trivial, trivial, trivial⟩

theorem a52885 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1322.g52885 ⟨a52884, a52883, trivial⟩

theorem a52886 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1322.g52886 ⟨trivial, trivial, trivial⟩

theorem a52887 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1322.g52887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52888 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1322.g52888 ⟨a52887, trivial, trivial⟩

theorem a52889 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52889 ⟨trivial, a52888, trivial⟩

theorem a52890 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52890 ⟨trivial, a52889, trivial⟩

theorem a52891 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1322.g52891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52892 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1322.g52892 ⟨a52891, a52890, a52886, trivial⟩

theorem a52893 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52893 ⟨trivial, a52892, trivial⟩

theorem a52894 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1322.g52894 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52895 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1322.g52895 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52896 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1322.g52896 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52897 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52897 ⟨trivial, a52896, trivial⟩

theorem a52898 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1322.g52898 ⟨trivial, a52897, trivial, a52895, trivial⟩

theorem a52899 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52899 ⟨trivial, a52898, trivial⟩

theorem a52900 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52900 ⟨trivial, a52899, trivial⟩

theorem a52901 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1322.g52901 ⟨trivial, trivial, trivial, trivial⟩

theorem a52902 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52902 ⟨trivial, a52901, trivial⟩

theorem a52903 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1322.g52903 ⟨trivial, a52902, trivial, trivial, trivial⟩

theorem a52904 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52904 ⟨trivial, a52903, trivial⟩

theorem a52905 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1322.g52905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52906 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1322.g52906 ⟨a52905, a52904, a52900, trivial, trivial, trivial, trivial, a52894, trivial⟩

theorem a52907 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1322.g52907 ⟨a52906, a52893, a52885, trivial, trivial, trivial, a52866, trivial⟩

theorem a52908 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1322.g52908 ⟨a52907, a52850, trivial, trivial, a52830, trivial⟩

theorem a52909 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1322.g52909 ⟨a52908, a52800, trivial⟩

theorem a52910 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1322.g52910 ⟨trivial, trivial, trivial⟩

theorem a52911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1322.g52911 ⟨a52910, trivial⟩

theorem a52912 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52912 ⟨trivial, a52911, trivial⟩

theorem a52913 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1322.g52913 ⟨trivial, a52912, trivial, trivial⟩

theorem a52914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1322.g52914 ⟨a52913, trivial⟩

theorem a52915 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1322.g52915 ⟨trivial, a52914, trivial⟩

theorem a52916 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1322.g52916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52917 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1322.g52917 ⟨a52916, a52915, trivial⟩

theorem a52918 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1322.g52918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52919 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1322.g52919 ⟨a52918, trivial, trivial, trivial, trivial, trivial⟩

theorem a52920 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1323.g52920 ⟨a52919, a52917, trivial⟩

theorem a52921 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1323.g52921 ⟨trivial, a52920, trivial⟩

theorem a52922 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1323.g52922 ⟨a52921, a52909, trivial⟩

theorem a52923 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1323.g52923 ⟨trivial, trivial, trivial, trivial⟩

theorem a52924 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1323.g52924 ⟨trivial, a52923, trivial⟩

theorem a52925 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1323.g52925 ⟨a52924, trivial⟩

theorem a52926 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1323.g52926 ⟨trivial, trivial, trivial⟩

theorem a52927 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1323.g52927 ⟨a52926, trivial⟩

theorem a52928 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1323.g52928 ⟨trivial, a52927, a52925, trivial⟩

theorem a52929 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1323.g52929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52930 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1323.g52930 ⟨trivial, a52929, trivial⟩

theorem a52931 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1323.g52931 ⟨trivial, a52930, trivial, trivial, trivial, trivial⟩

theorem a52932 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1323.g52932 ⟨trivial, trivial, trivial, a52931, trivial⟩

theorem a52933 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1323.g52933 ⟨a52932, trivial⟩

theorem a52934 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1323.g52934 ⟨trivial, a52933, trivial, trivial, trivial, trivial⟩

theorem a52935 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1323.g52935 ⟨a52934, a52928, trivial, trivial⟩

theorem a52936 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1323.g52936 ⟨a52935, trivial⟩

theorem a52937 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1323.g52937 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52938 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1323.g52938 ⟨a52937, trivial, trivial⟩

theorem a52939 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1323.g52939 ⟨a52938, a52936, trivial⟩

theorem a52940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1323.g52940 ⟨trivial, trivial, trivial⟩

theorem a52941 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1323.g52941 ⟨trivial, trivial, trivial, trivial⟩

theorem a52942 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1323.g52942 ⟨a52941, trivial⟩

theorem a52943 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1323.g52943 ⟨trivial, a52942, trivial, trivial, trivial⟩

theorem a52944 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1323.g52944 ⟨trivial, trivial, trivial, a52943, trivial⟩

theorem a52945 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1323.g52945 ⟨trivial, trivial, trivial⟩

theorem a52946 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1323.g52946 ⟨trivial, a52945, trivial, trivial⟩

theorem a52947 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1323.g52947 ⟨trivial, a52946, trivial⟩

theorem a52948 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1323.g52948 ⟨trivial, a52947, trivial⟩

theorem a52949 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 87 Block1323.g52949 ⟨trivial, a52948, trivial, a52944, trivial, trivial, trivial, trivial⟩

theorem a52950 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1323.g52950 ⟨a52949, trivial, trivial, a52940, trivial⟩

theorem a52951 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1323.g52951 ⟨a52950, a52939, trivial⟩

theorem a52952 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1323.g52952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52953 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1323.g52953 ⟨a52952, trivial, trivial⟩

theorem a52954 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1323.g52954 ⟨trivial, a52953, trivial⟩

theorem a52955 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1323.g52955 ⟨trivial, trivial, trivial⟩

theorem a52956 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1323.g52956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52957 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1323.g52957 ⟨a52956, a52955, a52954, trivial⟩

theorem a52958 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1323.g52958 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a52959 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1323.g52959 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
