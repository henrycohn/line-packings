module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2020
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2021
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2022
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2023
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0504

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a80800 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2020.g80800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80801 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2020.g80801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80802 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2020.g80802 ⟨a80801, trivial, trivial⟩

theorem a80803 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80803 ⟨trivial, a80802, trivial⟩

theorem a80804 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2020.g80804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80805 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2020.g80805 ⟨a80804, a80803, a80800, trivial, trivial⟩

theorem a80806 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2020.g80806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2020.g80807 ⟨a80806, trivial, trivial, trivial⟩

theorem a80808 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80808 ⟨trivial, a80807, trivial⟩

theorem a80809 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2020.g80809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80810 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2020.g80810 ⟨a80809, a80808, trivial, trivial, trivial⟩

theorem a80811 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80811 ⟨trivial, a80810, trivial⟩

theorem a80812 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2020.g80812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80813 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2020.g80813 ⟨a80812, a80811, trivial, trivial, trivial, trivial, a80805, trivial⟩

theorem a80814 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2020.g80814 ⟨a80813, a80799, a80765, a80762, trivial⟩

theorem a80815 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2020.g80815 ⟨trivial, trivial, trivial, trivial⟩

theorem a80816 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80816 ⟨trivial, a80815, trivial⟩

theorem a80817 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2020.g80817 ⟨trivial, a80816, trivial, trivial⟩

theorem a80818 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80818 ⟨trivial, a80817, trivial⟩

theorem a80819 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80819 ⟨trivial, a80818, trivial⟩

theorem a80820 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2020.g80820 ⟨a80819, trivial⟩

theorem a80821 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2020.g80821 ⟨trivial, trivial, trivial, trivial⟩

theorem a80822 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80822 ⟨trivial, a80821, trivial⟩

theorem a80823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2020.g80823 ⟨trivial, a80822, trivial, trivial⟩

theorem a80824 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80824 ⟨trivial, a80823, trivial⟩

theorem a80825 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2020.g80825 ⟨trivial, trivial, trivial, trivial⟩

theorem a80826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80826 ⟨trivial, a80825, trivial⟩

theorem a80827 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2020.g80827 ⟨trivial, a80826, trivial, trivial⟩

theorem a80828 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80828 ⟨trivial, a80827, trivial⟩

theorem a80829 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2020.g80829 ⟨trivial, a80828, trivial⟩

theorem a80830 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2020.g80830 ⟨trivial, a80829, a80824, trivial⟩

theorem a80831 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2020.g80831 ⟨a80830, a80820, trivial⟩

theorem a80832 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2020.g80832 ⟨trivial, trivial, trivial, trivial⟩

theorem a80833 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2020.g80833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80834 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2020.g80834 ⟨a80833, trivial, trivial, trivial, trivial, a80832, trivial⟩

theorem a80835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2020.g80835 ⟨a80834, trivial, trivial⟩

theorem a80836 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2020.g80836 ⟨trivial, trivial, a80835, trivial⟩

theorem a80837 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2020.g80837 ⟨trivial, trivial, trivial, trivial⟩

theorem a80838 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2020.g80838 ⟨trivial, trivial, trivial, trivial, trivial, a80837, trivial⟩

theorem a80839 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2020.g80839 ⟨a80838, trivial, trivial, trivial⟩

theorem a80840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2021.g80840 ⟨trivial, a80839, trivial⟩

theorem a80841 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2021.g80841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80842 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2021.g80842 ⟨trivial, a80841, trivial⟩

theorem a80843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2021.g80843 ⟨trivial, trivial, trivial, trivial, a80842, trivial⟩

theorem a80844 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2021.g80844 ⟨a80843, a80840, trivial⟩

theorem a80845 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2021.g80845 ⟨trivial, trivial, trivial, trivial⟩

theorem a80846 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2021.g80846 ⟨trivial, trivial, trivial, trivial, trivial, a80845, trivial⟩

theorem a80847 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2021.g80847 ⟨a80846, trivial, a80844, trivial⟩

theorem a80848 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2021.g80848 ⟨trivial, trivial, trivial, trivial⟩

theorem a80849 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2021.g80849 ⟨trivial, trivial, a80848, trivial⟩

theorem a80850 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2021.g80850 ⟨trivial, trivial, trivial⟩

theorem a80851 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2021.g80851 ⟨trivial, a80850, a80849, trivial⟩

theorem a80852 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2021.g80852 ⟨trivial, trivial, trivial⟩

theorem a80853 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2021.g80853 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80854 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2021.g80854 ⟨a80853, a80852, trivial⟩

theorem a80855 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2021.g80855 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80856 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2021.g80856 ⟨a80855, trivial, trivial⟩

theorem a80857 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2021.g80857 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80858 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2021.g80858 ⟨a80857, a80856, trivial⟩

theorem a80859 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2021.g80859 ⟨trivial, a80858, trivial⟩

theorem a80860 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2021.g80860 ⟨trivial, a80859, a80854, trivial⟩

theorem a80861 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2021.g80861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80862 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2021.g80862 ⟨trivial, a80861, trivial⟩

theorem a80863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2021.g80863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80864 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2021.g80864 ⟨a80863, a80862, trivial⟩

theorem a80865 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2021.g80865 ⟨trivial, trivial, trivial, trivial⟩

theorem a80866 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2021.g80866 ⟨trivial, trivial, trivial, trivial, a80865, trivial⟩

theorem a80867 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2021.g80867 ⟨a80866, a80864, trivial⟩

theorem a80868 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2021.g80868 ⟨trivial, a80867, trivial⟩

theorem a80869 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2021.g80869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2021.g80870 ⟨trivial, a80869, trivial⟩

theorem a80871 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2021.g80871 ⟨trivial, trivial, a80870, trivial⟩

theorem a80872 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2021.g80872 ⟨trivial, trivial, trivial, a80871, trivial⟩

theorem a80873 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2021.g80873 ⟨trivial, trivial, trivial, trivial⟩

theorem a80874 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2021.g80874 ⟨trivial, trivial, a80873, trivial⟩

theorem a80875 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2021.g80875 ⟨trivial, trivial, trivial, trivial⟩

theorem a80876 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2021.g80876 ⟨trivial, trivial, trivial, trivial⟩

theorem a80877 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2021.g80877 ⟨trivial, trivial, a80876, trivial⟩

theorem a80878 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2021.g80878 ⟨trivial, a80877, trivial⟩

theorem a80879 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2021.g80879 ⟨trivial, a80878, a80875, trivial⟩

theorem a80880 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2022.g80880 ⟨trivial, trivial, trivial, trivial⟩

theorem a80881 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80881 ⟨trivial, a80880, trivial⟩

theorem a80882 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2022.g80882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80883 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block2022.g80883 ⟨a80882, a80881, a80879, trivial, a80874, trivial, trivial, trivial, a80872, trivial⟩

theorem a80884 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2022.g80884 ⟨a80883, a80868, a80860, a80851, trivial, trivial, a80847, trivial⟩

theorem a80885 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2022.g80885 ⟨a80884, trivial, trivial⟩

theorem a80886 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2022.g80886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80887 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2022.g80887 ⟨a80886, trivial, trivial⟩

theorem a80888 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80888 ⟨trivial, a80887, trivial⟩

theorem a80889 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2022.g80889 ⟨a80888, a80885, trivial⟩

theorem a80890 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2022.g80890 ⟨trivial, trivial, trivial, trivial⟩

theorem a80891 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2022.g80891 ⟨trivial, trivial, trivial⟩

theorem a80892 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80892 ⟨trivial, a80891, trivial⟩

theorem a80893 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80893 ⟨trivial, a80892, trivial⟩

theorem a80894 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80894 ⟨trivial, a80893, trivial⟩

theorem a80895 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2022.g80895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80896 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2022.g80896 ⟨a80895, a80894, trivial, trivial, trivial, trivial, trivial, a80890, trivial⟩

theorem a80897 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2022.g80897 ⟨a80896, trivial, trivial⟩

theorem a80898 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2022.g80898 ⟨trivial, trivial, trivial, trivial⟩

theorem a80899 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2022.g80899 ⟨trivial, trivial, a80898, trivial⟩

theorem a80900 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2022.g80900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2022.g80901 ⟨a80900, trivial, trivial, trivial⟩

theorem a80902 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80902 ⟨trivial, a80901, trivial⟩

theorem a80903 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2022.g80903 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80904 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2022.g80904 ⟨a80903, a80902, trivial⟩

theorem a80905 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2022.g80905 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80906 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2022.g80906 ⟨a80905, a80904, trivial⟩

theorem a80907 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80907 ⟨trivial, a80906, trivial⟩

theorem a80908 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2022.g80908 ⟨trivial, trivial, trivial, trivial⟩

theorem a80909 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2022.g80909 ⟨trivial, trivial, trivial, trivial⟩

theorem a80910 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80910 ⟨trivial, a80909, trivial⟩

theorem a80911 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2022.g80911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80912 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2022.g80912 ⟨a80911, a80910, trivial, trivial, trivial, trivial, trivial, a80908, trivial⟩

theorem a80913 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2022.g80913 ⟨a80912, a80907, trivial, trivial⟩

theorem a80914 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80914 ⟨trivial, a80913, trivial⟩

theorem a80915 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2022.g80915 ⟨trivial, trivial, trivial, trivial⟩

theorem a80916 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2022.g80916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80917 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2022.g80917 ⟨trivial, a80916, trivial⟩

theorem a80918 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2022.g80918 ⟨trivial, a80917, trivial, trivial, trivial, trivial, trivial, a80915, trivial⟩

theorem a80919 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2022.g80919 ⟨a80918, a80914, a80899, trivial, trivial, trivial, a80897, trivial⟩

theorem a80920 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2023.g80920 ⟨a80919, a80889, a80836, trivial, trivial⟩

theorem a80921 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2023.g80921 ⟨trivial, trivial, trivial⟩

theorem a80922 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2023.g80922 ⟨trivial, trivial, a80921, trivial⟩

theorem a80923 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2023.g80923 ⟨trivial, trivial, trivial⟩

theorem a80924 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80924 ⟨trivial, a80923, trivial⟩

theorem a80925 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2023.g80925 ⟨trivial, trivial, trivial⟩

theorem a80926 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80926 ⟨trivial, a80925, trivial⟩

theorem a80927 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80927 ⟨trivial, a80926, trivial⟩

theorem a80928 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2023.g80928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80929 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2023.g80929 ⟨trivial, trivial, trivial, trivial⟩

theorem a80930 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80930 ⟨trivial, a80929, trivial⟩

theorem a80931 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2023.g80931 ⟨trivial, a80930, trivial, trivial, trivial, trivial, trivial, a80928, trivial⟩

theorem a80932 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2023.g80932 ⟨a80931, a80927, a80924, trivial, trivial, a80922, trivial⟩

theorem a80933 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2023.g80933 ⟨a80932, trivial, trivial⟩

theorem a80934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80934 ⟨trivial, a80933, trivial⟩

theorem a80935 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80935 ⟨trivial, a80934, trivial⟩

theorem a80936 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2023.g80936 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80937 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2023.g80937 ⟨a80936, trivial, trivial⟩

theorem a80938 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80938 ⟨trivial, a80937, trivial⟩

theorem a80939 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2023.g80939 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80940 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2023.g80940 ⟨a80939, a80938, trivial⟩

theorem a80941 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2023.g80941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2023.g80942 ⟨a80941, trivial, a80940, trivial⟩

theorem a80943 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2023.g80943 ⟨trivial, trivial, trivial, trivial⟩

theorem a80944 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80944 ⟨trivial, a80943, trivial⟩

theorem a80945 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80945 ⟨trivial, a80944, trivial⟩

theorem a80946 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2023.g80946 ⟨trivial, trivial, trivial⟩

theorem a80947 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80947 ⟨trivial, a80946, trivial⟩

theorem a80948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2023.g80948 ⟨trivial, trivial, trivial⟩

theorem a80949 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80949 ⟨trivial, a80948, trivial⟩

theorem a80950 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80950 ⟨trivial, a80949, trivial⟩

theorem a80951 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2023.g80951 ⟨trivial, a80950, a80947, trivial⟩

theorem a80952 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2023.g80952 ⟨trivial, trivial, trivial⟩

theorem a80953 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2023.g80953 ⟨a80952, trivial⟩

theorem a80954 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2023.g80954 ⟨trivial, trivial, trivial, trivial⟩

theorem a80955 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2023.g80955 ⟨trivial, trivial, trivial, a80954, trivial⟩

theorem a80956 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2023.g80956 ⟨trivial, trivial, trivial, trivial⟩

theorem a80957 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2023.g80957 ⟨trivial, trivial, trivial, trivial⟩

theorem a80958 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2023.g80958 ⟨trivial, a80957, trivial⟩

theorem a80959 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2023.g80959 ⟨trivial, a80958, a80956, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
