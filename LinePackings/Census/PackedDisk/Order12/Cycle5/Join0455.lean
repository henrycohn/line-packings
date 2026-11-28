module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1820
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1821
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1822
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1823
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0454

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a72800 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72800 ⟨trivial, a72799, trivial⟩

theorem a72801 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1820.g72801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72802 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1820.g72802 ⟨a72801, a72800, a72798, trivial⟩

theorem a72803 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72803 ⟨trivial, a72802, trivial⟩

theorem a72804 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1820.g72804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72805 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1820.g72805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72806 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72806 ⟨trivial, a72805, trivial⟩

theorem a72807 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1820.g72807 ⟨trivial, a72806, trivial, trivial, trivial, trivial, trivial, a72804, trivial⟩

theorem a72808 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1820.g72808 ⟨a72807, a72803, trivial, trivial, trivial, trivial, a72795, trivial⟩

theorem a72809 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1820.g72809 ⟨a72808, a72788, trivial, trivial, a72772, trivial⟩

theorem a72810 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1820.g72810 ⟨a72809, a72760, trivial⟩

theorem a72811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1820.g72811 ⟨trivial, trivial, trivial, trivial⟩

theorem a72812 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72812 ⟨trivial, a72811, trivial⟩

theorem a72813 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1820.g72813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72814 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1820.g72814 ⟨a72813, a72812, trivial, trivial⟩

theorem a72815 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1820.g72815 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72816 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1820.g72816 ⟨a72815, a72814, trivial⟩

theorem a72817 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1820.g72817 ⟨a72816, trivial⟩

theorem a72818 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1820.g72818 ⟨trivial, a72817, trivial, trivial⟩

theorem a72819 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1820.g72819 ⟨a72818, trivial⟩

theorem a72820 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1820.g72820 ⟨a72819, trivial⟩

theorem a72821 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1820.g72821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1820.g72822 ⟨a72821, trivial, trivial⟩

theorem a72823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72823 ⟨trivial, a72822, trivial⟩

theorem a72824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1820.g72824 ⟨trivial, trivial, trivial, trivial⟩

theorem a72825 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1820.g72825 ⟨trivial, trivial, trivial, trivial⟩

theorem a72826 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72826 ⟨trivial, a72825, trivial⟩

theorem a72827 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72827 ⟨trivial, a72826, trivial⟩

theorem a72828 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1820.g72828 ⟨trivial, trivial, trivial⟩

theorem a72829 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1820.g72829 ⟨trivial, a72828, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72830 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1820.g72830 ⟨a72829, a72827, trivial, trivial, a72824, trivial⟩

theorem a72831 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1820.g72831 ⟨a72830, a72823, trivial⟩

theorem a72832 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72832 ⟨trivial, a72831, trivial⟩

theorem a72833 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1820.g72833 ⟨trivial, trivial, trivial⟩

theorem a72834 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1820.g72834 ⟨trivial, trivial, trivial⟩

theorem a72835 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1820.g72835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72836 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1820.g72836 ⟨a72835, trivial, trivial⟩

theorem a72837 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72837 ⟨trivial, a72836, trivial⟩

theorem a72838 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1820.g72838 ⟨trivial, a72837, trivial⟩

theorem a72839 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1820.g72839 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72840 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1821.g72840 ⟨a72839, a72838, a72834, trivial⟩

theorem a72841 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72841 ⟨trivial, a72840, trivial⟩

theorem a72842 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1821.g72842 ⟨trivial, trivial, trivial, trivial⟩

theorem a72843 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72843 ⟨trivial, a72842, trivial⟩

theorem a72844 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1821.g72844 ⟨trivial, a72843, trivial, trivial, trivial⟩

theorem a72845 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1821.g72845 ⟨a72844, trivial⟩

theorem a72846 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1821.g72846 ⟨trivial, a72845, trivial, trivial, trivial, trivial⟩

theorem a72847 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1821.g72847 ⟨a72846, a72841, trivial, trivial, a72833, trivial⟩

theorem a72848 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1821.g72848 ⟨a72847, a72832, trivial, trivial⟩

theorem a72849 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1821.g72849 ⟨a72848, a72820, trivial⟩

theorem a72850 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1821.g72850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72851 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1821.g72851 ⟨a72850, trivial, trivial⟩

theorem a72852 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1821.g72852 ⟨trivial, trivial, trivial⟩

theorem a72853 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1821.g72853 ⟨trivial, a72852, trivial, trivial, trivial⟩

theorem a72854 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72854 ⟨trivial, a72853, trivial⟩

theorem a72855 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1821.g72855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72856 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1821.g72856 ⟨a72855, a72854, trivial, trivial, trivial, trivial⟩

theorem a72857 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1821.g72857 ⟨a72856, trivial, trivial, a72851, trivial⟩

theorem a72858 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1821.g72858 ⟨a72857, a72849, trivial⟩

theorem a72859 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1821.g72859 ⟨trivial, trivial, trivial⟩

theorem a72860 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72860 ⟨trivial, a72859, trivial⟩

theorem a72861 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72861 ⟨trivial, a72860, trivial⟩

theorem a72862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72862 ⟨trivial, a72861, trivial⟩

theorem a72863 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1821.g72863 ⟨trivial, trivial, trivial⟩

theorem a72864 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72864 ⟨trivial, a72863, trivial⟩

theorem a72865 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1821.g72865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1821.g72866 ⟨a72865, a72864, trivial, trivial, trivial, a72862, trivial⟩

theorem a72867 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1821.g72867 ⟨a72866, trivial, trivial⟩

theorem a72868 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1821.g72868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72869 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1821.g72869 ⟨a72868, trivial, trivial⟩

theorem a72870 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72870 ⟨trivial, a72869, trivial⟩

theorem a72871 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1821.g72871 ⟨trivial, trivial, trivial, trivial⟩

theorem a72872 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1821.g72872 ⟨trivial, trivial, trivial, trivial⟩

theorem a72873 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1821.g72873 ⟨trivial, a72872, trivial⟩

theorem a72874 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1821.g72874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72875 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1821.g72875 ⟨a72874, a72873, trivial, trivial, trivial, a72871, trivial⟩

theorem a72876 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1821.g72876 ⟨a72875, a72870, a72867, trivial⟩

theorem a72877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1821.g72877 ⟨trivial, trivial, trivial, trivial⟩

theorem a72878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1821.g72878 ⟨a72877, trivial, trivial⟩

theorem a72879 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1821.g72879 ⟨trivial, trivial, trivial⟩

theorem a72880 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1822.g72880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72881 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1822.g72881 ⟨a72880, a72879, trivial⟩

theorem a72882 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1822.g72882 ⟨trivial, trivial, trivial, trivial⟩

theorem a72883 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1822.g72883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72884 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1822.g72884 ⟨a72883, trivial, trivial, trivial, a72882, trivial⟩

theorem a72885 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1822.g72885 ⟨a72884, a72881, trivial⟩

theorem a72886 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72886 ⟨trivial, a72885, trivial⟩

theorem a72887 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1822.g72887 ⟨trivial, trivial, trivial⟩

theorem a72888 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1822.g72888 ⟨trivial, trivial, trivial, trivial⟩

theorem a72889 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72889 ⟨trivial, a72888, trivial⟩

theorem a72890 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1822.g72890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72891 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1822.g72891 ⟨a72890, a72889, trivial, trivial, trivial, a72887, trivial⟩

theorem a72892 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1822.g72892 ⟨a72891, a72886, a72878, trivial⟩

theorem a72893 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1822.g72893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72894 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1822.g72894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72895 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72895 ⟨trivial, a72894, trivial⟩

theorem a72896 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1822.g72896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72897 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1822.g72897 ⟨a72896, a72895, trivial, trivial, a72893, trivial⟩

theorem a72898 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1822.g72898 ⟨a72897, a72892, trivial⟩

theorem a72899 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1822.g72899 ⟨trivial, trivial, trivial⟩

theorem a72900 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72900 ⟨trivial, a72899, trivial⟩

theorem a72901 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1822.g72901 ⟨a72900, a72898, trivial⟩

theorem a72902 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1822.g72902 ⟨trivial, trivial, trivial⟩

theorem a72903 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72903 ⟨trivial, a72902, trivial⟩

theorem a72904 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72904 ⟨trivial, a72903, trivial⟩

theorem a72905 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1822.g72905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72906 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1822.g72906 ⟨a72905, a72904, trivial, trivial⟩

theorem a72907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1822.g72907 ⟨trivial, trivial, trivial, trivial⟩

theorem a72908 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72908 ⟨trivial, a72907, trivial⟩

theorem a72909 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1822.g72909 ⟨trivial, a72908, trivial, a72906, trivial⟩

theorem a72910 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1822.g72910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72911 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1822.g72911 ⟨a72910, trivial, trivial⟩

theorem a72912 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72912 ⟨trivial, a72911, trivial⟩

theorem a72913 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1822.g72913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72914 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1822.g72914 ⟨a72913, a72912, trivial, trivial, trivial⟩

theorem a72915 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1822.g72915 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72916 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72916 ⟨trivial, a72915, trivial⟩

theorem a72917 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1822.g72917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72918 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1822.g72918 ⟨a72917, a72916, a72914, trivial⟩

theorem a72919 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1822.g72919 ⟨trivial, a72918, trivial⟩

theorem a72920 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1823.g72920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72921 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1823.g72921 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72922 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1823.g72922 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72923 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72923 ⟨trivial, a72922, trivial⟩

theorem a72924 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1823.g72924 ⟨trivial, a72923, trivial, a72921, trivial⟩

theorem a72925 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72925 ⟨trivial, a72924, trivial⟩

theorem a72926 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1823.g72926 ⟨trivial, a72925, trivial, trivial, trivial, trivial, trivial, a72920, trivial⟩

theorem a72927 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1823.g72927 ⟨a72926, a72919, trivial, trivial, trivial, trivial, a72909, trivial⟩

theorem a72928 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1823.g72928 ⟨a72927, a72901, trivial, trivial, a72876, trivial⟩

theorem a72929 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1823.g72929 ⟨a72928, a72858, trivial⟩

theorem a72930 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1823.g72930 ⟨trivial, trivial, trivial⟩

theorem a72931 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1823.g72931 ⟨trivial, trivial, trivial⟩

theorem a72932 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72932 ⟨trivial, a72931, trivial⟩

theorem a72933 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1823.g72933 ⟨trivial, a72932, trivial, trivial, trivial, trivial⟩

theorem a72934 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1823.g72934 ⟨a72933, a72930, trivial⟩

theorem a72935 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72935 ⟨trivial, a72934, trivial⟩

theorem a72936 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1823.g72936 ⟨a72935, a72929, trivial⟩

theorem a72937 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1823.g72937 ⟨trivial, trivial, trivial⟩

theorem a72938 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1823.g72938 ⟨trivial, trivial, trivial⟩

theorem a72939 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72939 ⟨trivial, a72938, trivial⟩

theorem a72940 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1823.g72940 ⟨trivial, a72939, trivial, trivial, trivial, trivial⟩

theorem a72941 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1823.g72941 ⟨a72940, a72937, trivial⟩

theorem a72942 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1823.g72942 ⟨trivial, trivial, trivial⟩

theorem a72943 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1823.g72943 ⟨trivial, trivial, trivial⟩

theorem a72944 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72944 ⟨trivial, a72943, trivial⟩

theorem a72945 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1823.g72945 ⟨trivial, a72944, trivial, trivial, trivial, trivial⟩

theorem a72946 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1823.g72946 ⟨a72945, a72942, trivial⟩

theorem a72947 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72947 ⟨trivial, a72946, trivial⟩

theorem a72948 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1823.g72948 ⟨trivial, a72947, a72941, trivial⟩

theorem a72949 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1823.g72949 ⟨a72948, a72936, a72810, trivial⟩

theorem a72950 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1823.g72950 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72951 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1823.g72951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72952 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1823.g72952 ⟨a72951, trivial, trivial, a72950, trivial⟩

theorem a72953 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72953 ⟨trivial, a72952, trivial⟩

theorem a72954 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1823.g72954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72955 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1823.g72955 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72956 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1823.g72956 ⟨trivial, a72955, trivial⟩

theorem a72957 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1823.g72957 ⟨trivial, a72956, trivial, trivial, trivial, trivial, a72954, trivial⟩

theorem a72958 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1823.g72958 ⟨a72957, a72953, trivial, trivial, trivial⟩

theorem a72959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1823.g72959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
