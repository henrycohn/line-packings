module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1020
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1021
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1022
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1023
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0254

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a40800 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1020.g40800 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40801 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1020.g40801 ⟨trivial, trivial, trivial, trivial⟩

theorem a40802 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1020.g40802 ⟨trivial, trivial, a40801, trivial⟩

theorem a40803 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1020.g40803 ⟨trivial, a40802, trivial⟩

theorem a40804 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1020.g40804 ⟨trivial, a40803, trivial, trivial, trivial, trivial⟩

theorem a40805 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1020.g40805 ⟨trivial, trivial, trivial, trivial⟩

theorem a40806 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1020.g40806 ⟨trivial, a40805, trivial⟩

theorem a40807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1020.g40807 ⟨trivial, a40806, trivial, trivial, trivial, trivial⟩

theorem a40808 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1020.g40808 ⟨trivial, a40807, trivial⟩

theorem a40809 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1020.g40809 ⟨trivial, a40808, trivial, a40804, trivial⟩

theorem a40810 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1020.g40810 ⟨a40809, trivial⟩

theorem a40811 : GoodAt (mkPar 12 5) tab12 [6, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1020.g40811 ⟨trivial, a40810, trivial, trivial, trivial, trivial, a40800, trivial⟩

theorem a40812 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1020.g40812 ⟨a40811, a40799, trivial, trivial, trivial, trivial, a40774, trivial⟩

theorem a40813 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1020.g40813 ⟨a40812, a40767, trivial, trivial, a40739, trivial⟩

theorem a40814 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1020.g40814 ⟨a40813, trivial, trivial, a40729, trivial⟩

theorem a40815 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1020.g40815 ⟨a40814, trivial, trivial⟩

theorem a40816 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1020.g40816 ⟨trivial, trivial, trivial⟩

theorem a40817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1020.g40817 ⟨trivial, a40816, trivial⟩

theorem a40818 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1020.g40818 ⟨trivial, trivial, trivial⟩

theorem a40819 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1020.g40819 ⟨trivial, a40818, trivial⟩

theorem a40820 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1020.g40820 ⟨trivial, trivial, trivial, trivial⟩

theorem a40821 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1020.g40821 ⟨trivial, a40820, trivial⟩

theorem a40822 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1020.g40822 ⟨trivial, a40821, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40823 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1020.g40823 ⟨a40822, a40819, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40824 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1020.g40824 ⟨a40823, trivial, trivial, a40817, trivial⟩

theorem a40825 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1020.g40825 ⟨a40824, trivial, trivial⟩

theorem a40826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1020.g40826 ⟨trivial, trivial, trivial, trivial⟩

theorem a40827 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1020.g40827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40828 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1020.g40828 ⟨a40827, trivial, trivial, trivial, a40826, trivial⟩

theorem a40829 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1020.g40829 ⟨a40828, a40825, trivial⟩

theorem a40830 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1020.g40830 ⟨trivial, a40829, trivial⟩

theorem a40831 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1020.g40831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40832 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1020.g40832 ⟨a40831, trivial, trivial⟩

theorem a40833 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1020.g40833 ⟨trivial, trivial, a40832, trivial⟩

theorem a40834 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1020.g40834 ⟨trivial, trivial, trivial⟩

theorem a40835 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1020.g40835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40836 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1020.g40836 ⟨a40835, a40834, trivial, trivial, trivial, trivial⟩

theorem a40837 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1020.g40837 ⟨a40836, trivial, trivial⟩

theorem a40838 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1020.g40838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40839 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1020.g40839 ⟨a40838, trivial, a40837, trivial⟩

theorem a40840 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40840 ⟨trivial, a40839, trivial⟩

theorem a40841 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1021.g40841 ⟨trivial, trivial, trivial, trivial⟩

theorem a40842 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1021.g40842 ⟨trivial, trivial, trivial⟩

theorem a40843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40843 ⟨trivial, a40842, trivial⟩

theorem a40844 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1021.g40844 ⟨trivial, a40843, trivial, trivial⟩

theorem a40845 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1021.g40845 ⟨trivial, trivial, trivial, a40844, trivial⟩

theorem a40846 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40846 ⟨trivial, a40845, trivial⟩

theorem a40847 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1021.g40847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40848 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 47 Block1021.g40848 ⟨a40847, a40846, trivial, a40841, trivial, trivial, trivial, trivial, trivial⟩

theorem a40849 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1021.g40849 ⟨a40848, a40840, trivial, trivial, trivial, a40833, trivial⟩

theorem a40850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1021.g40850 ⟨a40849, a40830, trivial, trivial⟩

theorem a40851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1021.g40851 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40852 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1021.g40852 ⟨a40851, trivial, trivial⟩

theorem a40853 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1021.g40853 ⟨trivial, trivial, a40852, trivial⟩

theorem a40854 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1021.g40854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40855 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1021.g40855 ⟨a40854, trivial, trivial, trivial⟩

theorem a40856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1021.g40856 ⟨a40855, trivial, trivial⟩

theorem a40857 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40857 ⟨trivial, a40856, trivial⟩

theorem a40858 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1021.g40858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40859 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1021.g40859 ⟨a40858, trivial, trivial, trivial, trivial, trivial⟩

theorem a40860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1021.g40860 ⟨a40859, a40857, trivial⟩

theorem a40861 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40861 ⟨trivial, a40860, trivial⟩

theorem a40862 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1021.g40862 ⟨trivial, trivial, trivial, trivial⟩

theorem a40863 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40863 ⟨trivial, a40862, trivial⟩

theorem a40864 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1021.g40864 ⟨trivial, a40863, trivial, trivial, trivial, trivial, trivial⟩

theorem a40865 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1021.g40865 ⟨a40864, a40861, trivial, trivial⟩

theorem a40866 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1021.g40866 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40867 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1021.g40867 ⟨a40866, a40865, trivial⟩

theorem a40868 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40868 ⟨trivial, a40867, trivial⟩

theorem a40869 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1021.g40869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40870 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1021.g40870 ⟨trivial, trivial, trivial⟩

theorem a40871 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40871 ⟨trivial, a40870, trivial⟩

theorem a40872 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1021.g40872 ⟨trivial, a40871, trivial, trivial, trivial⟩

theorem a40873 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1021.g40873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40874 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40874 ⟨trivial, a40873, trivial⟩

theorem a40875 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1021.g40875 ⟨trivial, a40874, a40872, trivial⟩

theorem a40876 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40876 ⟨trivial, a40875, trivial⟩

theorem a40877 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1021.g40877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40878 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1021.g40878 ⟨trivial, a40877, trivial⟩

theorem a40879 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1021.g40879 ⟨trivial, a40878, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40880 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1022.g40880 ⟨a40879, a40876, trivial, trivial, trivial, trivial, a40869, trivial⟩

theorem a40881 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1022.g40881 ⟨a40880, a40868, trivial, trivial, a40853, trivial⟩

theorem a40882 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1022.g40882 ⟨a40881, trivial, trivial⟩

theorem a40883 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1022.g40883 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40884 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1022.g40884 ⟨a40883, trivial, trivial⟩

theorem a40885 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40885 ⟨trivial, a40884, trivial⟩

theorem a40886 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1022.g40886 ⟨a40885, a40882, trivial⟩

theorem a40887 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1022.g40887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40888 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1022.g40888 ⟨a40887, trivial, trivial, trivial, trivial, trivial⟩

theorem a40889 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1022.g40889 ⟨a40888, trivial, trivial⟩

theorem a40890 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1022.g40890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40891 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1022.g40891 ⟨a40890, trivial, a40889, trivial⟩

theorem a40892 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40892 ⟨trivial, a40891, trivial⟩

theorem a40893 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1022.g40893 ⟨trivial, trivial, trivial, trivial⟩

theorem a40894 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1022.g40894 ⟨trivial, trivial, trivial, a40893, trivial⟩

theorem a40895 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40895 ⟨trivial, a40894, trivial⟩

theorem a40896 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1022.g40896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40897 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1022.g40897 ⟨a40896, a40895, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40898 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1022.g40898 ⟨a40897, a40892, trivial, trivial, trivial⟩

theorem a40899 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1022.g40899 ⟨trivial, trivial, trivial⟩

theorem a40900 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1022.g40900 ⟨trivial, trivial, trivial⟩

theorem a40901 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40901 ⟨trivial, a40900, trivial⟩

theorem a40902 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1022.g40902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40903 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1022.g40903 ⟨a40902, a40901, trivial, trivial, trivial, a40899, trivial⟩

theorem a40904 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1022.g40904 ⟨a40903, trivial, trivial⟩

theorem a40905 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40905 ⟨trivial, a40904, trivial⟩

theorem a40906 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40906 ⟨trivial, a40905, trivial⟩

theorem a40907 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1022.g40907 ⟨trivial, trivial, trivial⟩

theorem a40908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40908 ⟨trivial, a40907, trivial⟩

theorem a40909 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1022.g40909 ⟨trivial, a40908, trivial, trivial⟩

theorem a40910 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1022.g40910 ⟨trivial, trivial, a40909, trivial⟩

theorem a40911 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40911 ⟨trivial, a40910, trivial⟩

theorem a40912 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1022.g40912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40913 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1022.g40913 ⟨a40912, a40911, trivial, trivial, trivial, trivial, trivial⟩

theorem a40914 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1022.g40914 ⟨a40913, a40906, trivial, trivial⟩

theorem a40915 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40915 ⟨trivial, a40914, trivial⟩

theorem a40916 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1022.g40916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40917 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1022.g40917 ⟨trivial, a40916, trivial⟩

theorem a40918 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1022.g40918 ⟨trivial, a40917, trivial, trivial, trivial, trivial⟩

theorem a40919 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1022.g40919 ⟨trivial, trivial, trivial⟩

theorem a40920 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40920 ⟨trivial, a40919, trivial⟩

theorem a40921 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1023.g40921 ⟨trivial, a40920, trivial, trivial⟩

theorem a40922 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1023.g40922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40923 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1023.g40923 ⟨a40922, a40921, trivial, trivial⟩

theorem a40924 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1023.g40924 ⟨trivial, trivial, a40923, trivial⟩

theorem a40925 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40925 ⟨trivial, a40924, trivial⟩

theorem a40926 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1023.g40926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40927 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40927 ⟨trivial, a40926, trivial⟩

theorem a40928 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1023.g40928 ⟨trivial, a40927, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40929 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1023.g40929 ⟨a40928, a40925, trivial, trivial, trivial⟩

theorem a40930 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40930 ⟨trivial, a40929, trivial⟩

theorem a40931 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1023.g40931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40932 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1023.g40932 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40933 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1023.g40933 ⟨trivial, trivial, trivial, a40932, trivial⟩

theorem a40934 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40934 ⟨trivial, a40933, trivial⟩

theorem a40935 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1023.g40935 ⟨trivial, a40934, trivial, trivial, trivial, trivial⟩

theorem a40936 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40936 ⟨trivial, a40935, trivial⟩

theorem a40937 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1023.g40937 ⟨trivial, a40936, trivial, trivial, trivial, trivial, trivial, a40931, trivial⟩

theorem a40938 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1023.g40938 ⟨a40937, a40930, trivial, trivial, trivial, trivial, trivial, a40918, trivial⟩

theorem a40939 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1023.g40939 ⟨a40938, a40915, trivial, trivial, trivial, trivial, a40898, trivial⟩

theorem a40940 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1023.g40940 ⟨a40939, a40886, trivial, trivial, a40850, trivial⟩

theorem a40941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1023.g40941 ⟨a40940, a40815, trivial⟩

theorem a40942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1023.g40942 ⟨trivial, trivial, trivial⟩

theorem a40943 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1023.g40943 ⟨trivial, trivial, trivial⟩

theorem a40944 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40944 ⟨trivial, a40943, trivial⟩

theorem a40945 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1023.g40945 ⟨trivial, a40944, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1023.g40946 ⟨a40945, trivial, trivial, a40942, trivial⟩

theorem a40947 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1023.g40947 ⟨a40946, trivial, trivial⟩

theorem a40948 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1023.g40948 ⟨trivial, trivial, trivial, trivial⟩

theorem a40949 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1023.g40949 ⟨trivial, trivial, trivial, trivial, a40948, trivial⟩

theorem a40950 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1023.g40950 ⟨a40949, a40947, trivial⟩

theorem a40951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1023.g40951 ⟨trivial, trivial, trivial⟩

theorem a40952 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1023.g40952 ⟨trivial, trivial, trivial⟩

theorem a40953 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40953 ⟨trivial, a40952, trivial⟩

theorem a40954 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40954 ⟨trivial, a40953, trivial⟩

theorem a40955 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1023.g40955 ⟨trivial, trivial, trivial, trivial⟩

theorem a40956 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1023.g40956 ⟨trivial, a40955, trivial⟩

theorem a40957 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1023.g40957 ⟨trivial, a40956, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40958 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1023.g40958 ⟨a40957, a40954, trivial, trivial, a40951, trivial⟩

theorem a40959 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1023.g40959 ⟨a40958, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
