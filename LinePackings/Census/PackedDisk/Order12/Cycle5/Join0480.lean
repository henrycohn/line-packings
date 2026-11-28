module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1920
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1921
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1922
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1923
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0479

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a76800 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1920.g76800 ⟨a76799, a76789, a76787, trivial, trivial, trivial, a76783, trivial⟩

theorem a76801 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1920.g76801 ⟨a76800, a76779, trivial, trivial, a76776, trivial⟩

theorem a76802 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1920.g76802 ⟨a76801, a76766, trivial⟩

theorem a76803 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1920.g76803 ⟨trivial, trivial, trivial, trivial⟩

theorem a76804 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1920.g76804 ⟨a76803, trivial⟩

theorem a76805 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76805 ⟨trivial, a76804, trivial⟩

theorem a76806 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76806 ⟨trivial, a76805, trivial⟩

theorem a76807 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1920.g76807 ⟨trivial, a76806, trivial, trivial⟩

theorem a76808 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1920.g76808 ⟨a76807, trivial, trivial⟩

theorem a76809 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76809 ⟨trivial, a76808, trivial⟩

theorem a76810 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76810 ⟨trivial, a76809, trivial⟩

theorem a76811 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76811 ⟨trivial, a76810, trivial⟩

theorem a76812 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1920.g76812 ⟨a76811, a76802, trivial⟩

theorem a76813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1920.g76813 ⟨trivial, trivial, trivial, trivial⟩

theorem a76814 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1920.g76814 ⟨a76813, trivial⟩

theorem a76815 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1920.g76815 ⟨trivial, a76814, trivial, trivial, trivial⟩

theorem a76816 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76816 ⟨trivial, a76815, trivial⟩

theorem a76817 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1920.g76817 ⟨trivial, trivial, trivial⟩

theorem a76818 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1920.g76818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76819 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1920.g76819 ⟨trivial, trivial, trivial, trivial⟩

theorem a76820 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76820 ⟨trivial, a76819, trivial⟩

theorem a76821 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76821 ⟨trivial, a76820, trivial⟩

theorem a76822 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1920.g76822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76823 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1920.g76823 ⟨a76822, a76821, a76818, trivial, trivial, a76817, trivial⟩

theorem a76824 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1920.g76824 ⟨a76823, a76816, trivial, trivial⟩

theorem a76825 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1920.g76825 ⟨a76824, trivial, trivial⟩

theorem a76826 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1920.g76826 ⟨trivial, trivial, trivial⟩

theorem a76827 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1920.g76827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76828 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1920.g76828 ⟨a76827, a76826, trivial⟩

theorem a76829 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1920.g76829 ⟨trivial, trivial, trivial⟩

theorem a76830 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1920.g76830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76831 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1920.g76831 ⟨a76830, a76829, trivial⟩

theorem a76832 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76832 ⟨trivial, a76831, trivial⟩

theorem a76833 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1920.g76833 ⟨trivial, trivial, trivial, trivial⟩

theorem a76834 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1920.g76834 ⟨trivial, trivial, trivial, trivial⟩

theorem a76835 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1920.g76835 ⟨trivial, a76834, trivial⟩

theorem a76836 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 183 Block1920.g76836 ⟨trivial, a76835, trivial, trivial, a76833, trivial, trivial, trivial, trivial⟩

theorem a76837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1920.g76837 ⟨a76836, a76832, trivial, trivial, a76828, trivial⟩

theorem a76838 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1920.g76838 ⟨a76837, a76825, trivial⟩

theorem a76839 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1920.g76839 ⟨trivial, trivial, trivial, trivial⟩

theorem a76840 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1921.g76840 ⟨trivial, trivial, a76839, trivial⟩

theorem a76841 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76841 ⟨trivial, a76840, trivial⟩

theorem a76842 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1921.g76842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1921.g76843 ⟨a76842, a76841, trivial, trivial, trivial, trivial⟩

theorem a76844 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1921.g76844 ⟨a76843, trivial, trivial⟩

theorem a76845 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1921.g76845 ⟨trivial, trivial, trivial, trivial⟩

theorem a76846 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1921.g76846 ⟨trivial, trivial, trivial⟩

theorem a76847 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76847 ⟨trivial, a76846, trivial⟩

theorem a76848 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1921.g76848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76849 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1921.g76849 ⟨a76848, a76847, trivial, trivial, a76845, trivial⟩

theorem a76850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1921.g76850 ⟨a76849, a76844, trivial⟩

theorem a76851 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76851 ⟨trivial, a76850, trivial⟩

theorem a76852 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1921.g76852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76853 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1921.g76853 ⟨a76852, trivial, trivial⟩

theorem a76854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1921.g76854 ⟨trivial, trivial, trivial⟩

theorem a76855 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76855 ⟨trivial, a76854, trivial⟩

theorem a76856 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1921.g76856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76857 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1921.g76857 ⟨a76856, a76855, a76853, trivial⟩

theorem a76858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1921.g76858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76859 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1921.g76859 ⟨a76858, trivial, trivial⟩

theorem a76860 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1921.g76860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76861 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1921.g76861 ⟨a76860, trivial, trivial⟩

theorem a76862 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76862 ⟨trivial, a76861, trivial⟩

theorem a76863 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1921.g76863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76864 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1921.g76864 ⟨a76863, a76862, a76859, trivial⟩

theorem a76865 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76865 ⟨trivial, a76864, trivial⟩

theorem a76866 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1921.g76866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76867 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1921.g76867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76868 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76868 ⟨trivial, a76867, trivial⟩

theorem a76869 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block1921.g76869 ⟨trivial, a76868, trivial, trivial, trivial, trivial, trivial, trivial, a76866, trivial⟩

theorem a76870 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1921.g76870 ⟨a76869, a76865, trivial, trivial, trivial, trivial, a76857, trivial⟩

theorem a76871 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1921.g76871 ⟨a76870, a76851, a76838, trivial⟩

theorem a76872 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1921.g76872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76873 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1921.g76873 ⟨a76872, trivial, trivial⟩

theorem a76874 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76874 ⟨trivial, a76873, trivial⟩

theorem a76875 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1921.g76875 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76876 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1921.g76876 ⟨a76875, a76874, trivial⟩

theorem a76877 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1921.g76877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76878 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1921.g76878 ⟨a76877, trivial, trivial⟩

theorem a76879 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1921.g76879 ⟨trivial, a76878, trivial⟩

theorem a76880 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1922.g76880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76881 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1922.g76881 ⟨a76880, a76879, trivial, trivial, trivial⟩

theorem a76882 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1922.g76882 ⟨a76881, trivial, trivial⟩

theorem a76883 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1922.g76883 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76884 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1922.g76884 ⟨a76883, a76882, trivial⟩

theorem a76885 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1922.g76885 ⟨trivial, trivial, trivial, trivial⟩

theorem a76886 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1922.g76886 ⟨trivial, trivial, trivial, trivial⟩

theorem a76887 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1922.g76887 ⟨trivial, a76886, trivial⟩

theorem a76888 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1922.g76888 ⟨trivial, a76887, trivial⟩

theorem a76889 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1922.g76889 ⟨trivial, a76888, trivial, trivial, a76885, trivial⟩

theorem a76890 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1922.g76890 ⟨a76889, a76884, trivial⟩

theorem a76891 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1922.g76891 ⟨trivial, a76890, trivial⟩

theorem a76892 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1922.g76892 ⟨trivial, a76891, a76876, trivial⟩

theorem a76893 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1922.g76893 ⟨trivial, trivial, trivial, trivial⟩

theorem a76894 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1922.g76894 ⟨a76893, trivial⟩

theorem a76895 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1922.g76895 ⟨trivial, a76894, trivial, trivial, trivial⟩

theorem a76896 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1922.g76896 ⟨a76895, trivial, trivial⟩

theorem a76897 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1922.g76897 ⟨a76896, trivial⟩

theorem a76898 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1922.g76898 ⟨trivial, trivial, trivial, trivial⟩

theorem a76899 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1922.g76899 ⟨a76898, trivial⟩

theorem a76900 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1922.g76900 ⟨trivial, a76899, trivial, trivial⟩

theorem a76901 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1922.g76901 ⟨trivial, a76900, trivial⟩

theorem a76902 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1922.g76902 ⟨trivial, trivial, trivial⟩

theorem a76903 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1922.g76903 ⟨trivial, a76902, trivial, trivial⟩

theorem a76904 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1922.g76904 ⟨trivial, a76903, trivial⟩

theorem a76905 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1922.g76905 ⟨trivial, a76904, trivial, trivial, trivial, trivial, trivial⟩

theorem a76906 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1922.g76906 ⟨a76905, a76901, trivial, trivial⟩

theorem a76907 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1922.g76907 ⟨a76906, a76897, trivial⟩

theorem a76908 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1922.g76908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76909 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1922.g76909 ⟨a76908, trivial, trivial⟩

theorem a76910 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1922.g76910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76911 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1922.g76911 ⟨a76910, trivial, trivial⟩

theorem a76912 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1922.g76912 ⟨trivial, a76911, trivial⟩

theorem a76913 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1922.g76913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76914 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1922.g76914 ⟨a76913, a76912, trivial, trivial, a76909, trivial⟩

theorem a76915 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1922.g76915 ⟨a76914, a76907, trivial⟩

theorem a76916 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1922.g76916 ⟨trivial, trivial, trivial, trivial⟩

theorem a76917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1922.g76917 ⟨a76916, trivial⟩

theorem a76918 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1922.g76918 ⟨trivial, a76917, trivial⟩

theorem a76919 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1922.g76919 ⟨trivial, a76918, trivial⟩

theorem a76920 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76920 ⟨trivial, a76919, trivial⟩

theorem a76921 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1923.g76921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76922 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1923.g76922 ⟨a76921, a76920, trivial, trivial, trivial, trivial⟩

theorem a76923 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1923.g76923 ⟨a76922, trivial, trivial⟩

theorem a76924 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1923.g76924 ⟨trivial, trivial, trivial, trivial⟩

theorem a76925 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1923.g76925 ⟨trivial, trivial, trivial⟩

theorem a76926 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76926 ⟨trivial, a76925, trivial⟩

theorem a76927 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1923.g76927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76928 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1923.g76928 ⟨a76927, a76926, trivial, trivial, a76924, trivial⟩

theorem a76929 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1923.g76929 ⟨a76928, a76923, trivial⟩

theorem a76930 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76930 ⟨trivial, a76929, trivial⟩

theorem a76931 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1923.g76931 ⟨trivial, trivial, trivial⟩

theorem a76932 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1923.g76932 ⟨trivial, trivial, a76931, trivial⟩

theorem a76933 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1923.g76933 ⟨trivial, trivial, trivial⟩

theorem a76934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1923.g76934 ⟨trivial, trivial, trivial⟩

theorem a76935 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76935 ⟨trivial, a76934, trivial⟩

theorem a76936 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1923.g76936 ⟨trivial, a76935, a76933, trivial⟩

theorem a76937 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76937 ⟨trivial, a76936, trivial⟩

theorem a76938 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1923.g76938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76939 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1923.g76939 ⟨a76938, a76937, trivial, trivial, trivial, a76932, trivial⟩

theorem a76940 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1923.g76940 ⟨a76939, a76930, a76915, trivial⟩

theorem a76941 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1923.g76941 ⟨trivial, trivial, trivial, trivial⟩

theorem a76942 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76942 ⟨trivial, a76941, trivial⟩

theorem a76943 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1923.g76943 ⟨a76942, a76940, trivial⟩

theorem a76944 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1923.g76944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76945 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1923.g76945 ⟨a76944, trivial, trivial⟩

theorem a76946 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1923.g76946 ⟨trivial, trivial, trivial, trivial⟩

theorem a76947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1923.g76947 ⟨trivial, trivial, a76946, trivial⟩

theorem a76948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76948 ⟨trivial, a76947, trivial⟩

theorem a76949 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1923.g76949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76950 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1923.g76950 ⟨a76949, a76948, trivial⟩

theorem a76951 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76951 ⟨trivial, a76950, trivial⟩

theorem a76952 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1923.g76952 ⟨trivial, trivial, trivial, trivial⟩

theorem a76953 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76953 ⟨trivial, a76952, trivial⟩

theorem a76954 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1923.g76954 ⟨trivial, a76953, trivial, trivial, trivial, trivial, trivial⟩

theorem a76955 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1923.g76955 ⟨a76954, a76951, a76945, trivial⟩

theorem a76956 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1923.g76956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76957 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1923.g76957 ⟨a76956, trivial, trivial⟩

theorem a76958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1923.g76958 ⟨trivial, trivial, trivial⟩

theorem a76959 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1923.g76959 ⟨trivial, a76958, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
