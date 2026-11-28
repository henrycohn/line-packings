module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0120
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0121
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0122
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0123
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0023
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0025
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0027
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0028
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0029

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a4800 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4800 ⟨trivial, a4799, trivial⟩

theorem a4801 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0120.g4801 ⟨trivial, a4800, trivial, a4798, trivial⟩

theorem a4802 : GoodAt (mkPar 10 4) tab10 [4, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0120.g4802 ⟨trivial, trivial, a4801, trivial⟩

theorem a4803 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0120.g4803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4804 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4804 ⟨trivial, trivial, trivial, trivial⟩

theorem a4805 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0120.g4805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4806 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0120.g4806 ⟨a4805, a4804, a4803, trivial⟩

theorem a4807 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4807 ⟨trivial, a4806, trivial⟩

theorem a4808 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0120.g4808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4809 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0120.g4809 ⟨a4808, a4807, trivial, trivial, trivial, trivial⟩

theorem a4810 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4810 ⟨trivial, trivial, trivial, trivial⟩

theorem a4811 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4811 ⟨trivial, trivial, trivial, trivial⟩

theorem a4812 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4812 ⟨trivial, a4811, trivial⟩

theorem a4813 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0120.g4813 ⟨trivial, a4812, trivial, trivial⟩

theorem a4814 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0120.g4814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4815 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0120.g4815 ⟨trivial, trivial, a4814, trivial⟩

theorem a4816 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4816 ⟨trivial, a4815, trivial⟩

theorem a4817 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0120.g4817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4818 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0120.g4818 ⟨a4817, a4816, a4813, trivial, trivial, trivial⟩

theorem a4819 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4819 ⟨trivial, a4818, trivial⟩

theorem a4820 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0120.g4820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4821 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0120.g4821 ⟨a4820, a4819, a4810, trivial, a4809, trivial⟩

theorem a4822 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0120.g4822 ⟨trivial, a4821, trivial⟩

theorem a4823 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0120.g4823 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4824 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0120.g4824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4825 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0120.g4825 ⟨a4824, trivial⟩

theorem a4826 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0120.g4826 ⟨a4825, trivial, trivial, trivial, trivial, trivial⟩

theorem a4827 : GoodAt (mkPar 10 4) tab10 [5, 6, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0120.g4827 ⟨a4826, trivial⟩

theorem a4828 : GoodAt (mkPar 10 4) tab10 [6, 6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0120.g4828 ⟨a4827, trivial, trivial, trivial, trivial, a4823, trivial⟩

theorem a4829 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0120.g4829 ⟨a4828, a4822, a4802, a4797, trivial, trivial, a4794, trivial⟩

theorem a4830 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0120.g4830 ⟨a4829, a4781, a4705, a4684, trivial, trivial, a4677, trivial⟩

theorem a4831 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0120.g4831 ⟨a4830, a4613, a4375, trivial, trivial, a4339, trivial⟩

theorem a4832 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0120.g4832 ⟨a4831, a4148, a3750, trivial⟩

theorem a4833 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0120.g4833 ⟨trivial, trivial, trivial, trivial⟩

theorem a4834 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0120.g4834 ⟨a4833, trivial, trivial⟩

theorem a4835 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0120.g4835 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4836 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0120.g4836 ⟨a4835, trivial, trivial, trivial⟩

theorem a4837 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0120.g4837 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4838 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0120.g4838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4839 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0120.g4839 ⟨a4838, trivial, trivial, a4837, trivial⟩

theorem a4840 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0121.g4840 ⟨a4839, trivial, trivial, a4836, trivial⟩

theorem a4841 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4841 ⟨a4840, a4834, trivial⟩

theorem a4842 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0121.g4842 ⟨trivial, trivial, trivial⟩

theorem a4843 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4843 ⟨trivial, a4842, trivial⟩

theorem a4844 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4844 ⟨a4843, a4841, trivial⟩

theorem a4845 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0121.g4845 ⟨trivial, trivial, trivial⟩

theorem a4846 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0121.g4846 ⟨trivial, trivial, trivial⟩

theorem a4847 : GoodAt (mkPar 10 4) tab10 [2, 1, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4847 ⟨trivial, trivial, trivial, trivial⟩

theorem a4848 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0121.g4848 ⟨a4847, a4846, a4845, trivial⟩

theorem a4849 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4849 ⟨a4848, a4844, trivial⟩

theorem a4850 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0121.g4850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4851 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0121.g4851 ⟨a4850, trivial, trivial, trivial⟩

theorem a4852 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0121.g4852 ⟨trivial, trivial, trivial⟩

theorem a4853 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4853 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4854 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0121.g4854 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4855 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0121.g4855 ⟨a4854, trivial, trivial, trivial, a4853, trivial⟩

theorem a4856 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0121.g4856 ⟨a4855, a4852, trivial, a4851, trivial⟩

theorem a4857 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4857 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4858 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4858 ⟨trivial, a4857, trivial⟩

theorem a4859 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0121.g4859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4860 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0121.g4860 ⟨a4859, a4858, trivial, trivial, trivial, trivial⟩

theorem a4861 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0121.g4861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4862 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4862 ⟨trivial, a4861, trivial⟩

theorem a4863 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4864 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0121.g4864 ⟨trivial, trivial, trivial, trivial, trivial, a4863, trivial⟩

theorem a4865 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0121.g4865 ⟨a4864, a4862, trivial, trivial, a4860, trivial⟩

theorem a4866 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0121.g4866 ⟨a4865, a4856, trivial⟩

theorem a4867 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4867 ⟨trivial, trivial, trivial, trivial⟩

theorem a4868 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4868 ⟨trivial, a4867, trivial⟩

theorem a4869 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0121.g4869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4870 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0121.g4870 ⟨a4869, a4868, trivial, trivial, trivial, trivial⟩

theorem a4871 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0121.g4871 ⟨trivial, trivial, trivial, trivial⟩

theorem a4872 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4872 ⟨trivial, a4871, trivial⟩

theorem a4873 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0121.g4873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4874 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0121.g4874 ⟨a4873, a4872, trivial, trivial, trivial, trivial⟩

theorem a4875 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4875 ⟨trivial, a4874, trivial⟩

theorem a4876 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4877 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0121.g4877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4878 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0121.g4878 ⟨trivial, a4877, trivial⟩

theorem a4879 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0121.g4879 ⟨trivial, a4878, trivial, trivial, trivial, trivial, a4876, trivial⟩

theorem a4880 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0122.g4880 ⟨a4879, a4875, a4870, trivial⟩

theorem a4881 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4882 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4883 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4883 ⟨trivial, a4882, trivial⟩

theorem a4884 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4885 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0122.g4885 ⟨a4884, a4883, a4881, trivial⟩

theorem a4886 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4886 ⟨trivial, a4885, trivial⟩

theorem a4887 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4888 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4889 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4889 ⟨trivial, a4888, trivial⟩

theorem a4890 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0122.g4890 ⟨trivial, a4889, trivial, a4887, trivial⟩

theorem a4891 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4891 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4892 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4892 ⟨trivial, a4891, trivial⟩

theorem a4893 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0122.g4893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4894 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0122.g4894 ⟨a4893, a4892, trivial, trivial, trivial, trivial, a4890, trivial⟩

theorem a4895 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0122.g4895 ⟨a4894, a4886, trivial, trivial, trivial, a4880, trivial⟩

theorem a4896 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0122.g4896 ⟨a4895, trivial, a4866, trivial⟩

theorem a4897 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4898 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0122.g4898 ⟨a4897, trivial, trivial, trivial⟩

theorem a4899 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0122.g4899 ⟨trivial, trivial, trivial⟩

theorem a4900 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4901 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4901 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4902 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0122.g4902 ⟨a4901, trivial, trivial, trivial, a4900, trivial⟩

theorem a4903 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0122.g4903 ⟨a4902, a4899, a4898, trivial⟩

theorem a4904 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4904 ⟨trivial, a4903, trivial⟩

theorem a4905 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0122.g4905 ⟨trivial, trivial, trivial, trivial⟩

theorem a4906 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0122.g4906 ⟨a4905, a4904, trivial⟩

theorem a4907 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4908 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4908 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4909 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0122.g4909 ⟨trivial, trivial, trivial, trivial, a4908, trivial⟩

theorem a4910 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0122.g4910 ⟨a4909, trivial, a4907, trivial⟩

theorem a4911 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4911 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4912 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4912 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4913 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4913 ⟨trivial, a4912, trivial⟩

theorem a4914 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0122.g4914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4915 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0122.g4915 ⟨a4914, a4913, trivial, a4911, trivial⟩

theorem a4916 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0122.g4916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4917 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0122.g4917 ⟨trivial, a4916, trivial⟩

theorem a4918 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0122.g4918 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4919 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0122.g4919 ⟨trivial, trivial, trivial, trivial, trivial, a4918, trivial⟩

theorem a4920 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0123.g4920 ⟨a4919, a4917, trivial, trivial, a4915, trivial⟩

theorem a4921 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0123.g4921 ⟨a4920, a4910, trivial⟩

theorem a4922 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0123.g4922 ⟨trivial, trivial, trivial⟩

theorem a4923 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4923 ⟨trivial, a4922, trivial⟩

theorem a4924 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0123.g4924 ⟨a4923, a4921, trivial⟩

theorem a4925 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4925 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4926 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0123.g4926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4927 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0123.g4927 ⟨a4926, trivial, trivial, trivial, a4925, trivial⟩

theorem a4928 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4929 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4929 ⟨trivial, a4928, trivial⟩

theorem a4930 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0123.g4930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4931 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0123.g4931 ⟨trivial, trivial, trivial, trivial, trivial, a4930, trivial⟩

theorem a4932 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0123.g4932 ⟨a4931, a4929, a4927, trivial⟩

theorem a4933 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4933 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4934 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4934 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4935 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4935 ⟨trivial, a4934, trivial⟩

theorem a4936 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0123.g4936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4937 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0123.g4937 ⟨a4936, a4935, a4933, trivial⟩

theorem a4938 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4938 ⟨trivial, a4937, trivial⟩

theorem a4939 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0123.g4939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4940 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0123.g4940 ⟨trivial, trivial, trivial⟩

theorem a4941 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0123.g4941 ⟨trivial, a4940, trivial, a4939, trivial⟩

theorem a4942 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4943 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4943 ⟨trivial, a4942, trivial⟩

theorem a4944 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0123.g4944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4945 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0123.g4945 ⟨a4944, a4943, trivial, trivial, trivial, trivial, a4941, trivial⟩

theorem a4946 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0123.g4946 ⟨a4945, a4938, trivial, a4932, trivial⟩

theorem a4947 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0123.g4947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4948 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0123.g4948 ⟨a4947, trivial, trivial, trivial, trivial⟩

theorem a4949 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4949 ⟨trivial, a4948, trivial⟩

theorem a4950 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4950 ⟨trivial, a4949, trivial⟩

theorem a4951 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4952 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0123.g4952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4953 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4953 ⟨trivial, a4952, trivial⟩

theorem a4954 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0123.g4954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4955 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0123.g4955 ⟨trivial, trivial, trivial, trivial, trivial, a4954, trivial⟩

theorem a4956 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0123.g4956 ⟨a4955, a4953, a4951, trivial⟩

theorem a4957 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0123.g4957 ⟨trivial, a4956, trivial⟩

theorem a4958 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0123.g4958 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4959 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0123.g4959 ⟨trivial, trivial, trivial, a4958, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
