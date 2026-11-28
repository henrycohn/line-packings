module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0120
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0121
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0122
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0123
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0029

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a4800 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4800 ⟨trivial, a4799, trivial⟩

theorem a4801 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0120.g4801 ⟨trivial, a4800, trivial, trivial⟩

theorem a4802 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0120.g4802 ⟨trivial, trivial, a4801, trivial⟩

theorem a4803 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0120.g4803 ⟨trivial, trivial, trivial⟩

theorem a4804 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4804 ⟨trivial, a4803, trivial⟩

theorem a4805 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0120.g4805 ⟨trivial, a4804, trivial, trivial⟩

theorem a4806 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4806 ⟨trivial, a4805, trivial⟩

theorem a4807 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0120.g4807 ⟨trivial, a4806, a4802, trivial⟩

theorem a4808 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0120.g4808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4809 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0120.g4809 ⟨a4808, trivial, trivial⟩

theorem a4810 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0120.g4810 ⟨trivial, trivial, a4809, trivial⟩

theorem a4811 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4811 ⟨trivial, trivial, trivial, trivial⟩

theorem a4812 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0120.g4812 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4813 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0120.g4813 ⟨a4812, trivial, a4811, trivial⟩

theorem a4814 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0120.g4814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4815 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0120.g4815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4816 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0120.g4816 ⟨a4815, trivial, trivial, trivial, trivial, a4814, trivial⟩

theorem a4817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0120.g4817 ⟨a4816, a4813, trivial⟩

theorem a4818 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4818 ⟨trivial, a4817, trivial⟩

theorem a4819 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4819 ⟨trivial, trivial, trivial, trivial⟩

theorem a4820 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0120.g4820 ⟨trivial, trivial, a4819, trivial⟩

theorem a4821 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4821 ⟨trivial, trivial, trivial, trivial⟩

theorem a4822 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0120.g4822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4823 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4823 ⟨trivial, trivial, trivial, trivial⟩

theorem a4824 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0120.g4824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4825 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0120.g4825 ⟨a4824, trivial, a4823, trivial⟩

theorem a4826 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4826 ⟨trivial, a4825, trivial⟩

theorem a4827 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0120.g4827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4828 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0120.g4828 ⟨a4827, a4826, trivial, a4822, a4821, trivial, trivial, a4820, trivial⟩

theorem a4829 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0120.g4829 ⟨a4828, a4818, trivial, trivial⟩

theorem a4830 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4830 ⟨trivial, a4829, trivial⟩

theorem a4831 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4831 ⟨trivial, trivial, trivial, trivial⟩

theorem a4832 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4832 ⟨trivial, trivial, trivial, trivial⟩

theorem a4833 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4833 ⟨trivial, trivial, trivial, trivial⟩

theorem a4834 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0120.g4834 ⟨trivial, trivial, a4833, trivial⟩

theorem a4835 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4835 ⟨trivial, a4834, trivial⟩

theorem a4836 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0120.g4836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4837 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0120.g4837 ⟨a4836, a4835, trivial, trivial, trivial⟩

theorem a4838 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4838 ⟨trivial, a4837, trivial⟩

theorem a4839 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 174 Block0120.g4839 ⟨trivial, a4838, trivial, a4832, trivial, trivial, trivial, a4831, trivial⟩

theorem a4840 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0121.g4840 ⟨a4839, a4830, a4810, a4807, trivial, trivial, a4798, trivial⟩

theorem a4841 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0121.g4841 ⟨a4840, a4788, trivial, trivial⟩

theorem a4842 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0121.g4842 ⟨trivial, trivial, trivial⟩

theorem a4843 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4843 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4844 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4844 ⟨trivial, a4843, trivial⟩

theorem a4845 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0121.g4845 ⟨trivial, trivial, trivial, trivial, trivial, a4844, trivial⟩

theorem a4846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0121.g4846 ⟨a4845, a4842, trivial, trivial⟩

theorem a4847 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4847 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4848 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0121.g4848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4847, trivial⟩

theorem a4849 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0121.g4849 ⟨a4848, trivial, a4846, trivial⟩

theorem a4850 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4851 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0121.g4851 ⟨a4850, trivial, trivial⟩

theorem a4852 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4852 ⟨trivial, a4851, trivial⟩

theorem a4853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4853 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4854 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4855 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4855 ⟨a4854, a4853, trivial⟩

theorem a4856 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4856 ⟨trivial, a4855, trivial⟩

theorem a4857 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4857 ⟨trivial, a4856, trivial⟩

theorem a4858 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4859 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4859 ⟨a4858, a4857, trivial⟩

theorem a4860 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4860 ⟨trivial, trivial, trivial, trivial⟩

theorem a4861 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4862 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4862 ⟨a4861, a4860, trivial⟩

theorem a4863 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0121.g4863 ⟨a4862, trivial⟩

theorem a4864 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4864 ⟨trivial, trivial, trivial, trivial⟩

theorem a4865 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0121.g4865 ⟨trivial, trivial, a4864, trivial, trivial⟩

theorem a4866 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4867 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4867 ⟨trivial, a4866, trivial⟩

theorem a4868 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0121.g4868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4869 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0121.g4869 ⟨a4868, a4867, trivial, a4865, trivial⟩

theorem a4870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4870 ⟨trivial, trivial, trivial, trivial⟩

theorem a4871 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4871 ⟨trivial, a4870, trivial⟩

theorem a4872 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4872 ⟨trivial, a4871, trivial⟩

theorem a4873 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4873 ⟨trivial, a4872, trivial⟩

theorem a4874 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0121.g4874 ⟨trivial, trivial, trivial⟩

theorem a4875 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4875 ⟨trivial, a4874, trivial⟩

theorem a4876 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4876 ⟨trivial, trivial, trivial, trivial⟩

theorem a4877 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0121.g4877 ⟨trivial, trivial, a4876, trivial⟩

theorem a4878 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0121.g4878 ⟨a4877, trivial⟩

theorem a4879 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4880 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0122.g4880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a4879, trivial⟩

theorem a4881 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 30 Block0122.g4881 ⟨a4880, a4878, a4875, a4873, trivial, trivial, trivial, trivial, a4869, trivial⟩

theorem a4882 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0122.g4882 ⟨a4881, a4863, a4859, a4852, trivial, trivial, a4849, trivial⟩

theorem a4883 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0122.g4883 ⟨a4882, trivial, trivial⟩

theorem a4884 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4884 ⟨trivial, a4883, trivial⟩

theorem a4885 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4885 ⟨trivial, trivial, trivial, trivial⟩

theorem a4886 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0122.g4886 ⟨trivial, trivial, trivial⟩

theorem a4887 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0122.g4887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4888 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 110 Block0122.g4888 ⟨a4887, trivial, trivial, a4886, trivial, trivial, trivial, a4885, trivial⟩

theorem a4889 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0122.g4889 ⟨a4888, trivial, trivial, trivial⟩

theorem a4890 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4890 ⟨trivial, trivial, trivial, trivial⟩

theorem a4891 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0122.g4892 ⟨a4891, a4890, trivial⟩

theorem a4893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4893 ⟨trivial, a4892, trivial⟩

theorem a4894 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0122.g4894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4895 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0122.g4895 ⟨a4894, a4893, trivial, trivial⟩

theorem a4896 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4896 ⟨trivial, a4895, trivial⟩

theorem a4897 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4897 ⟨trivial, a4896, trivial⟩

theorem a4898 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4898 ⟨trivial, a4897, trivial⟩

theorem a4899 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0122.g4899 ⟨trivial, trivial, trivial⟩

theorem a4900 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4900 ⟨trivial, a4899, trivial⟩

theorem a4901 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0122.g4901 ⟨trivial, a4900, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4902 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0122.g4902 ⟨a4901, trivial, trivial⟩

theorem a4903 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4903 ⟨trivial, a4902, trivial⟩

theorem a4904 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4904 ⟨trivial, a4903, trivial⟩

theorem a4905 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4905 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4906 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0122.g4906 ⟨a4905, trivial, trivial, trivial⟩

theorem a4907 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0122.g4908 ⟨a4907, a4906, trivial⟩

theorem a4909 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4909 ⟨trivial, a4908, trivial⟩

theorem a4910 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4910 ⟨trivial, trivial, trivial, trivial⟩

theorem a4911 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0122.g4911 ⟨trivial, trivial, a4910, trivial⟩

theorem a4912 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4912 ⟨trivial, trivial, trivial, trivial⟩

theorem a4913 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4913 ⟨trivial, trivial, trivial, trivial⟩

theorem a4914 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0122.g4914 ⟨trivial, trivial, a4913, trivial⟩

theorem a4915 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4915 ⟨trivial, a4914, trivial⟩

theorem a4916 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0122.g4916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4917 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0122.g4917 ⟨a4916, a4915, trivial, a4912, trivial, trivial, trivial, a4911, trivial⟩

theorem a4918 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0122.g4918 ⟨a4917, a4909, trivial, trivial⟩

theorem a4919 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4919 ⟨trivial, a4918, trivial⟩

theorem a4920 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4921 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4921 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4922 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4922 ⟨trivial, a4921, trivial⟩

theorem a4923 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4923 ⟨trivial, a4922, trivial⟩

theorem a4924 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4924 ⟨trivial, a4923, trivial⟩

theorem a4925 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4925 ⟨trivial, trivial, trivial, trivial⟩

theorem a4926 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4926 ⟨trivial, a4925, trivial⟩

theorem a4927 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0123.g4927 ⟨trivial, a4926, trivial, trivial, trivial⟩

theorem a4928 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4928 ⟨trivial, a4927, trivial⟩

theorem a4929 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 350 Block0123.g4929 ⟨trivial, a4928, trivial, a4924, trivial, trivial, trivial, trivial, a4920, trivial⟩

theorem a4930 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0123.g4930 ⟨a4929, a4919, a4904, a4898, trivial, trivial, a4889, trivial⟩

theorem a4931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0123.g4931 ⟨a4930, a4884, trivial, trivial⟩

theorem a4932 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4932 ⟨trivial, trivial, trivial, trivial⟩

theorem a4933 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4933 ⟨trivial, a4932, trivial⟩

theorem a4934 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0123.g4934 ⟨a4933, a4931, trivial⟩

theorem a4935 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0123.g4935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4936 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0123.g4936 ⟨a4935, trivial, trivial⟩

theorem a4937 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4937 ⟨trivial, a4936, trivial⟩

theorem a4938 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0123.g4938 ⟨trivial, a4937, trivial, trivial, trivial⟩

theorem a4939 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4939 ⟨trivial, trivial, trivial, trivial⟩

theorem a4940 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4940 ⟨trivial, trivial, trivial, trivial⟩

theorem a4941 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0123.g4941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4942 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 110 Block0123.g4942 ⟨a4941, trivial, trivial, a4940, trivial, trivial, trivial, a4939, trivial⟩

theorem a4943 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0123.g4943 ⟨a4942, trivial, trivial⟩

theorem a4944 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4944 ⟨trivial, a4943, trivial⟩

theorem a4945 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4945 ⟨trivial, trivial, trivial, trivial⟩

theorem a4946 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4946 ⟨trivial, a4945, trivial⟩

theorem a4947 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 383 Block0123.g4947 ⟨trivial, a4946, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4948 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0123.g4948 ⟨a4947, a4944, a4938, trivial, trivial⟩

theorem a4949 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4949 ⟨trivial, trivial, trivial, trivial⟩

theorem a4950 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4950 ⟨trivial, trivial, trivial, trivial⟩

theorem a4951 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0123.g4951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4952 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 110 Block0123.g4952 ⟨a4951, trivial, trivial, a4950, trivial, trivial, trivial, a4949, trivial⟩

theorem a4953 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0123.g4953 ⟨a4952, trivial, trivial, trivial⟩

theorem a4954 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4954 ⟨trivial, a4953, trivial⟩

theorem a4955 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4955 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4956 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4956 ⟨trivial, a4955, trivial⟩

theorem a4957 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 191 Block0123.g4957 ⟨trivial, a4956, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4958 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0123.g4958 ⟨a4957, a4954, trivial, trivial, trivial⟩

theorem a4959 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4959 ⟨trivial, a4958, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
