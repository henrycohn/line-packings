module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0120
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0121
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0122
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0123
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0028
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0029

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a4800 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0120.g4800 ⟨trivial, trivial, trivial⟩

theorem a4801 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4801 ⟨trivial, trivial, trivial, trivial⟩

theorem a4802 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4802 ⟨trivial, a4801, trivial⟩

theorem a4803 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0120.g4803 ⟨trivial, a4802, trivial, trivial, trivial, trivial, trivial, a4800, trivial⟩

theorem a4804 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0120.g4804 ⟨a4803, a4799, a4786, trivial, trivial⟩

theorem a4805 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4805 ⟨trivial, a4804, trivial⟩

theorem a4806 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4806 ⟨trivial, trivial, trivial, trivial⟩

theorem a4807 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4807 ⟨trivial, a4806, trivial⟩

theorem a4808 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0120.g4808 ⟨trivial, a4807, trivial, trivial, trivial⟩

theorem a4809 : GoodAt (mkPar 11 4) tab11 [3, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4809 ⟨trivial, trivial, trivial, trivial⟩

theorem a4810 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4810 ⟨trivial, trivial, trivial, trivial⟩

theorem a4811 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0120.g4811 ⟨trivial, trivial, a4810, trivial⟩

theorem a4812 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4812 ⟨trivial, a4811, trivial⟩

theorem a4813 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0120.g4813 ⟨trivial, a4812, trivial, trivial, trivial, trivial⟩

theorem a4814 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4814 ⟨trivial, a4813, trivial⟩

theorem a4815 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0120.g4815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4816 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0120.g4816 ⟨a4815, a4814, trivial, a4809, trivial, trivial, a4808, trivial⟩

theorem a4817 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0120.g4817 ⟨a4816, a4805, a4785, a4781, trivial, trivial, a4776, trivial⟩

theorem a4818 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0120.g4818 ⟨a4817, a4764, a4719, trivial, a4718, trivial⟩

theorem a4819 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0120.g4819 ⟨a4818, a4675, a4558, trivial⟩

theorem a4820 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0120.g4820 ⟨trivial, trivial, trivial⟩

theorem a4821 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0120.g4821 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4822 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0120.g4822 ⟨a4821, a4820, trivial⟩

theorem a4823 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4823 ⟨trivial, a4822, trivial⟩

theorem a4824 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0120.g4824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4825 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0120.g4825 ⟨a4824, a4823, trivial, trivial, trivial, trivial⟩

theorem a4826 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0120.g4826 ⟨a4825, trivial, trivial⟩

theorem a4827 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0120.g4827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4828 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0120.g4828 ⟨a4827, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4829 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0120.g4829 ⟨a4828, trivial, trivial⟩

theorem a4830 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4830 ⟨trivial, a4829, trivial⟩

theorem a4831 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0120.g4831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4832 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0120.g4832 ⟨a4831, trivial, trivial⟩

theorem a4833 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4833 ⟨trivial, trivial, trivial, trivial⟩

theorem a4834 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4834 ⟨trivial, a4833, trivial⟩

theorem a4835 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0120.g4835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4836 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0120.g4836 ⟨a4835, a4834, trivial, trivial, a4832, trivial⟩

theorem a4837 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0120.g4837 ⟨a4836, a4830, a4826, trivial⟩

theorem a4838 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4838 ⟨trivial, a4837, trivial⟩

theorem a4839 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0120.g4839 ⟨a4838, a4819, trivial⟩

theorem a4840 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0121.g4840 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4841 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0121.g4841 ⟨trivial, trivial, trivial, a4840, trivial⟩

theorem a4842 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4842 ⟨trivial, trivial, trivial, trivial⟩

theorem a4843 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0121.g4843 ⟨trivial, trivial, trivial, a4842, trivial, trivial⟩

theorem a4844 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4844 ⟨trivial, trivial, trivial, trivial⟩

theorem a4845 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4845 ⟨trivial, a4844, trivial⟩

theorem a4846 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0121.g4846 ⟨trivial, trivial, a4845, trivial⟩

theorem a4847 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4848 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0121.g4848 ⟨a4847, trivial, trivial, trivial, trivial, trivial⟩

theorem a4849 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4849 ⟨trivial, a4848, trivial⟩

theorem a4850 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4851 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0121.g4851 ⟨a4850, a4849, trivial, trivial, trivial, trivial⟩

theorem a4852 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4853 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4853 ⟨a4852, a4851, trivial⟩

theorem a4854 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4854 ⟨trivial, trivial, trivial, trivial⟩

theorem a4855 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4856 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4856 ⟨trivial, a4855, trivial⟩

theorem a4857 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4857 ⟨trivial, a4856, trivial⟩

theorem a4858 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4858 ⟨trivial, a4857, trivial⟩

theorem a4859 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4860 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0121.g4860 ⟨a4859, a4858, a4854, trivial⟩

theorem a4861 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0121.g4861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4862 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0121.g4862 ⟨trivial, trivial, a4861, trivial⟩

theorem a4863 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4863 ⟨trivial, a4862, trivial⟩

theorem a4864 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0121.g4864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4865 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0121.g4865 ⟨a4864, a4863, trivial, trivial, trivial, trivial⟩

theorem a4866 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0121.g4866 ⟨a4865, a4860, a4853, trivial⟩

theorem a4867 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4867 ⟨trivial, trivial, trivial, trivial⟩

theorem a4868 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4868 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4869 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4869 ⟨trivial, a4868, trivial⟩

theorem a4870 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0121.g4870 ⟨trivial, a4869, trivial, trivial, a4867, trivial⟩

theorem a4871 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4871 ⟨a4870, a4866, trivial⟩

theorem a4872 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4872 ⟨trivial, a4871, trivial⟩

theorem a4873 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0121.g4873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4874 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4874 ⟨trivial, a4873, trivial⟩

theorem a4875 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0121.g4875 ⟨trivial, a4874, trivial, trivial, trivial, trivial, trivial⟩

theorem a4876 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4876 ⟨trivial, a4875, trivial⟩

theorem a4877 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0121.g4877 ⟨trivial, trivial, a4876, trivial⟩

theorem a4878 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0121.g4878 ⟨trivial, trivial, a4877, trivial⟩

theorem a4879 : GoodAt (mkPar 11 4) tab11 [2, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4880 : GoodAt (mkPar 11 4) tab11 [3, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4880 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4881 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4881 ⟨trivial, trivial, trivial, trivial⟩

theorem a4882 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0122.g4882 ⟨trivial, trivial, a4881, trivial⟩

theorem a4883 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4884 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0122.g4884 ⟨trivial, trivial, a4883, trivial⟩

theorem a4885 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4886 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0122.g4886 ⟨trivial, a4885, a4884, trivial⟩

theorem a4887 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4887 ⟨trivial, trivial, trivial, trivial⟩

theorem a4888 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4888 ⟨trivial, a4887, trivial⟩

theorem a4889 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0122.g4889 ⟨trivial, a4888, a4886, trivial⟩

theorem a4890 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4890 ⟨trivial, a4889, trivial⟩

theorem a4891 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0122.g4891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4892 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 18 Block0122.g4892 ⟨a4891, a4890, a4882, trivial, a4880, a4879, trivial, a4878, trivial⟩

theorem a4893 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 1 Block0122.g4893 ⟨a4892, a4872, a4846, a4843, a4841, trivial, trivial⟩

theorem a4894 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0122.g4894 ⟨a4893, trivial, trivial⟩

theorem a4895 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4896 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0122.g4896 ⟨a4895, trivial, trivial, trivial⟩

theorem a4897 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0122.g4897 ⟨a4896, trivial⟩

theorem a4898 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4898 ⟨trivial, trivial, trivial, trivial⟩

theorem a4899 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4900 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0122.g4900 ⟨a4899, a4898, trivial⟩

theorem a4901 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4902 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0122.g4902 ⟨a4901, a4900, a4897, trivial⟩

theorem a4903 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4903 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4904 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0122.g4904 ⟨a4903, a4902, trivial⟩

theorem a4905 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4905 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4906 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0122.g4906 ⟨trivial, trivial, a4905, trivial⟩

theorem a4907 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0122.g4907 ⟨trivial, trivial, trivial⟩

theorem a4908 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4908 ⟨trivial, a4907, trivial⟩

theorem a4909 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4909 ⟨trivial, a4908, trivial⟩

theorem a4910 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0122.g4910 ⟨trivial, trivial, a4909, trivial, trivial⟩

theorem a4911 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0122.g4911 ⟨trivial, trivial, trivial⟩

theorem a4912 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4912 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4913 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0122.g4913 ⟨a4912, trivial, a4911, trivial⟩

theorem a4914 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4914 ⟨trivial, a4913, trivial⟩

theorem a4915 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4915 ⟨trivial, a4914, trivial⟩

theorem a4916 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4916 ⟨trivial, a4915, trivial⟩

theorem a4917 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4918 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0122.g4918 ⟨a4917, trivial, trivial, trivial⟩

theorem a4919 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4919 ⟨trivial, a4918, trivial⟩

theorem a4920 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0123.g4920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4921 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0123.g4921 ⟨a4920, trivial, trivial⟩

theorem a4922 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0123.g4922 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4923 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0123.g4923 ⟨a4922, a4921, a4919, trivial⟩

theorem a4924 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0123.g4924 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4925 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0123.g4925 ⟨a4924, a4923, trivial⟩

theorem a4926 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4926 ⟨trivial, a4925, trivial⟩

theorem a4927 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4927 ⟨trivial, trivial, trivial, trivial⟩

theorem a4928 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0123.g4928 ⟨trivial, trivial, a4927, trivial⟩

theorem a4929 : GoodAt (mkPar 11 4) tab11 [4, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4930 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4930 ⟨trivial, trivial, trivial, trivial⟩

theorem a4931 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0123.g4931 ⟨trivial, trivial, a4930, trivial⟩

theorem a4932 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4932 ⟨trivial, a4931, trivial⟩

theorem a4933 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4933 ⟨trivial, a4932, trivial⟩

theorem a4934 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4934 ⟨trivial, trivial, trivial, trivial⟩

theorem a4935 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0123.g4935 ⟨trivial, trivial, a4934, trivial⟩

theorem a4936 : GoodAt (mkPar 11 4) tab11 [7, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4936 ⟨trivial, a4935, trivial⟩

theorem a4937 : GoodAt (mkPar 11 4) tab11 [8, 6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0123.g4937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4938 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0123.g4938 ⟨a4937, a4936, a4933, trivial, a4929, trivial, trivial, trivial, a4928, trivial⟩

theorem a4939 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0123.g4939 ⟨a4938, a4926, a4916, a4910, a4906, trivial, a4904, trivial⟩

theorem a4940 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0123.g4940 ⟨a4939, trivial, trivial⟩

theorem a4941 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0123.g4941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4942 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0123.g4942 ⟨a4941, trivial, trivial⟩

theorem a4943 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4943 ⟨trivial, a4942, trivial⟩

theorem a4944 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0123.g4944 ⟨a4943, a4940, trivial⟩

theorem a4945 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4945 ⟨trivial, trivial, trivial, trivial⟩

theorem a4946 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4946 ⟨trivial, a4945, trivial⟩

theorem a4947 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0123.g4947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4948 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4948 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4949 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4949 ⟨trivial, trivial, trivial, trivial⟩

theorem a4950 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0123.g4950 ⟨trivial, trivial, a4949, trivial⟩

theorem a4951 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4951 ⟨trivial, a4950, trivial⟩

theorem a4952 : GoodAt (mkPar 11 4) tab11 [7, 1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0123.g4952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4953 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 22 Block0123.g4953 ⟨a4952, a4951, a4948, trivial, a4947, trivial, trivial, a4946, trivial⟩

theorem a4954 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0123.g4954 ⟨a4953, trivial, trivial⟩

theorem a4955 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0123.g4955 ⟨trivial, trivial, trivial, trivial⟩

theorem a4956 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0123.g4956 ⟨trivial, trivial, trivial, a4955, trivial⟩

theorem a4957 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0123.g4957 ⟨trivial, trivial, trivial⟩

theorem a4958 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4958 ⟨trivial, a4957, trivial⟩

theorem a4959 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0123.g4959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
