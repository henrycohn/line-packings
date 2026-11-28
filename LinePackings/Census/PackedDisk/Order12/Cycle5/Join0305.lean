module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1220
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1221
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1222
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1223
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0304

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a48800 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1220.g48800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48801 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48801 ⟨trivial, a48800, trivial⟩

theorem a48802 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1220.g48802 ⟨trivial, a48801, trivial, trivial, trivial, trivial⟩

theorem a48803 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1220.g48803 ⟨a48802, trivial, a48799, trivial⟩

theorem a48804 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1220.g48804 ⟨trivial, trivial, trivial, trivial⟩

theorem a48805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48805 ⟨trivial, a48804, trivial⟩

theorem a48806 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48806 ⟨trivial, a48805, trivial⟩

theorem a48807 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1220.g48807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48808 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1220.g48808 ⟨a48807, a48806, trivial, trivial⟩

theorem a48809 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1220.g48809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48810 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1220.g48810 ⟨trivial, trivial, trivial, trivial, trivial, a48809, trivial⟩

theorem a48811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1220.g48811 ⟨a48810, trivial, a48808, trivial⟩

theorem a48812 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48812 ⟨trivial, a48811, trivial⟩

theorem a48813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1220.g48813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48814 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1220.g48814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48815 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1220.g48815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48816 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48816 ⟨trivial, a48815, trivial⟩

theorem a48817 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1220.g48817 ⟨trivial, a48816, trivial, a48814, trivial⟩

theorem a48818 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48818 ⟨trivial, a48817, trivial⟩

theorem a48819 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1220.g48819 ⟨trivial, a48818, trivial, trivial, trivial, a48813, trivial⟩

theorem a48820 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1220.g48820 ⟨a48819, a48812, a48803, trivial⟩

theorem a48821 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1220.g48821 ⟨a48820, trivial⟩

theorem a48822 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1220.g48822 ⟨trivial, trivial, trivial, trivial⟩

theorem a48823 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1220.g48823 ⟨trivial, trivial, a48822, trivial⟩

theorem a48824 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48824 ⟨trivial, a48823, trivial⟩

theorem a48825 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1220.g48825 ⟨trivial, a48824, trivial, trivial, trivial⟩

theorem a48826 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1220.g48826 ⟨a48825, trivial⟩

theorem a48827 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1220.g48827 ⟨a48826, a48821, trivial, trivial, a48797, trivial⟩

theorem a48828 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1220.g48828 ⟨a48827, a48788, trivial, a48759, trivial⟩

theorem a48829 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1220.g48829 ⟨a48828, trivial, trivial⟩

theorem a48830 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1220.g48830 ⟨a48829, a48737, trivial⟩

theorem a48831 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1220.g48831 ⟨trivial, trivial, trivial, trivial⟩

theorem a48832 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48832 ⟨trivial, a48831, trivial⟩

theorem a48833 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1220.g48833 ⟨a48832, trivial⟩

theorem a48834 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1220.g48834 ⟨trivial, a48833, trivial, trivial, trivial⟩

theorem a48835 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1220.g48835 ⟨a48834, trivial, trivial⟩

theorem a48836 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1220.g48836 ⟨a48835, trivial⟩

theorem a48837 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48837 ⟨trivial, a48836, trivial⟩

theorem a48838 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1220.g48838 ⟨trivial, trivial, trivial, trivial⟩

theorem a48839 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1220.g48839 ⟨trivial, a48838, trivial⟩

theorem a48840 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48840 ⟨trivial, a48839, trivial⟩

theorem a48841 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1221.g48841 ⟨trivial, trivial, trivial, trivial⟩

theorem a48842 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48842 ⟨trivial, a48841, trivial⟩

theorem a48843 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1221.g48843 ⟨trivial, a48842, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48844 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1221.g48844 ⟨a48843, a48840, trivial, trivial, trivial, trivial, trivial⟩

theorem a48845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1221.g48845 ⟨a48844, trivial, trivial, trivial⟩

theorem a48846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1221.g48846 ⟨a48845, a48837, trivial⟩

theorem a48847 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1221.g48847 ⟨trivial, trivial, trivial⟩

theorem a48848 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1221.g48848 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48849 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1221.g48849 ⟨a48848, trivial, a48847, trivial⟩

theorem a48850 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1221.g48850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1221.g48851 ⟨a48850, trivial, trivial, trivial, trivial⟩

theorem a48852 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1221.g48852 ⟨a48851, trivial, trivial⟩

theorem a48853 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48853 ⟨trivial, a48852, trivial⟩

theorem a48854 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1221.g48854 ⟨trivial, trivial, trivial, trivial⟩

theorem a48855 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48855 ⟨trivial, a48854, trivial⟩

theorem a48856 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48856 ⟨trivial, a48855, trivial⟩

theorem a48857 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1221.g48857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48858 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1221.g48858 ⟨a48857, a48856, trivial, trivial, trivial, trivial⟩

theorem a48859 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1221.g48859 ⟨a48858, a48853, trivial⟩

theorem a48860 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48860 ⟨trivial, a48859, trivial⟩

theorem a48861 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1221.g48861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48862 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1221.g48862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48863 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1221.g48863 ⟨a48862, trivial, trivial, trivial⟩

theorem a48864 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48864 ⟨trivial, a48863, trivial⟩

theorem a48865 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1221.g48865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48866 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1221.g48866 ⟨a48865, a48864, trivial, trivial, trivial, trivial, trivial, a48861, trivial⟩

theorem a48867 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1221.g48867 ⟨a48866, a48860, trivial, trivial, a48849, trivial⟩

theorem a48868 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1221.g48868 ⟨a48867, a48846, trivial⟩

theorem a48869 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1221.g48869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48870 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1221.g48870 ⟨a48869, trivial, trivial⟩

theorem a48871 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1221.g48871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48872 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1221.g48872 ⟨a48871, trivial, trivial, trivial⟩

theorem a48873 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1221.g48873 ⟨a48872, trivial, trivial⟩

theorem a48874 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48874 ⟨trivial, a48873, trivial⟩

theorem a48875 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1221.g48875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48876 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1221.g48876 ⟨a48875, trivial, trivial, trivial, trivial, trivial⟩

theorem a48877 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1221.g48877 ⟨a48876, a48874, trivial⟩

theorem a48878 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1221.g48878 ⟨trivial, a48877, trivial⟩

theorem a48879 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1221.g48879 ⟨trivial, trivial, trivial, trivial⟩

theorem a48880 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48880 ⟨trivial, a48879, trivial⟩

theorem a48881 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1222.g48881 ⟨trivial, a48880, trivial, trivial, trivial, trivial, trivial⟩

theorem a48882 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1222.g48882 ⟨a48881, a48878, a48870, trivial⟩

theorem a48883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1222.g48883 ⟨trivial, trivial, trivial⟩

theorem a48884 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1222.g48884 ⟨trivial, trivial, trivial, trivial⟩

theorem a48885 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48885 ⟨trivial, a48884, trivial⟩

theorem a48886 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1222.g48886 ⟨trivial, a48885, trivial, trivial, trivial⟩

theorem a48887 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1222.g48887 ⟨a48886, a48883, trivial⟩

theorem a48888 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1222.g48888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1222.g48889 ⟨a48888, trivial, trivial, trivial, trivial⟩

theorem a48890 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1222.g48890 ⟨a48889, trivial, trivial⟩

theorem a48891 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1222.g48891 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48892 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1222.g48892 ⟨a48891, a48890, trivial⟩

theorem a48893 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1222.g48893 ⟨trivial, trivial, trivial, trivial⟩

theorem a48894 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48894 ⟨trivial, a48893, trivial⟩

theorem a48895 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1222.g48895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48896 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1222.g48896 ⟨a48895, a48894, trivial, trivial, trivial, trivial⟩

theorem a48897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1222.g48897 ⟨a48896, a48892, trivial⟩

theorem a48898 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48898 ⟨trivial, a48897, trivial⟩

theorem a48899 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1222.g48899 ⟨trivial, trivial, trivial, trivial⟩

theorem a48900 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1222.g48900 ⟨trivial, trivial, trivial, trivial⟩

theorem a48901 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48901 ⟨trivial, a48900, trivial⟩

theorem a48902 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1222.g48902 ⟨trivial, a48901, trivial, trivial, trivial, a48899, trivial⟩

theorem a48903 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1222.g48903 ⟨a48902, a48898, a48887, trivial⟩

theorem a48904 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48904 ⟨trivial, a48903, trivial⟩

theorem a48905 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1222.g48905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48906 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1222.g48906 ⟨a48905, trivial, trivial, trivial⟩

theorem a48907 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48907 ⟨trivial, a48906, trivial⟩

theorem a48908 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1222.g48908 ⟨trivial, a48907, trivial, trivial, trivial⟩

theorem a48909 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1222.g48909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48910 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1222.g48910 ⟨a48909, trivial, trivial, trivial, trivial⟩

theorem a48911 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1222.g48911 ⟨trivial, trivial, trivial, trivial⟩

theorem a48912 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1222.g48912 ⟨trivial, trivial, trivial, trivial⟩

theorem a48913 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48913 ⟨trivial, a48912, trivial⟩

theorem a48914 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48914 ⟨trivial, a48913, trivial⟩

theorem a48915 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1222.g48915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48916 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 4 Block1222.g48916 ⟨a48915, trivial, a48914, a48911, trivial⟩

theorem a48917 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1222.g48917 ⟨trivial, a48916, trivial⟩

theorem a48918 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1222.g48918 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48919 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1222.g48919 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48920 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48920 ⟨trivial, a48919, trivial⟩

theorem a48921 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1223.g48921 ⟨trivial, a48920, trivial, trivial, trivial, a48918, trivial⟩

theorem a48922 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1223.g48922 ⟨a48921, a48917, a48910, trivial⟩

theorem a48923 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1223.g48923 ⟨a48922, trivial⟩

theorem a48924 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48924 ⟨trivial, a48923, trivial⟩

theorem a48925 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1223.g48925 ⟨trivial, trivial, trivial, trivial⟩

theorem a48926 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1223.g48926 ⟨trivial, trivial, trivial⟩

theorem a48927 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1223.g48927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48928 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1223.g48928 ⟨a48927, trivial, a48926, trivial⟩

theorem a48929 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48929 ⟨trivial, a48928, trivial⟩

theorem a48930 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1223.g48930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48931 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1223.g48931 ⟨a48930, a48929, trivial, a48925, trivial⟩

theorem a48932 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48932 ⟨trivial, a48931, trivial⟩

theorem a48933 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1223.g48933 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48934 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48934 ⟨trivial, a48933, trivial⟩

theorem a48935 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1223.g48935 ⟨trivial, a48934, trivial, trivial, trivial, trivial⟩

theorem a48936 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1223.g48936 ⟨a48935, trivial⟩

theorem a48937 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1223.g48937 ⟨trivial, a48936, trivial, trivial, trivial, trivial, trivial⟩

theorem a48938 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1223.g48938 ⟨a48937, a48932, a48924, trivial, trivial, a48908, trivial⟩

theorem a48939 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1223.g48939 ⟨a48938, a48904, trivial, trivial, a48882, trivial⟩

theorem a48940 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1223.g48940 ⟨a48939, trivial, trivial, a48868, trivial⟩

theorem a48941 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1223.g48941 ⟨a48940, a48830, trivial⟩

theorem a48942 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1223.g48942 ⟨trivial, trivial, trivial⟩

theorem a48943 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48943 ⟨trivial, a48942, trivial⟩

theorem a48944 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48944 ⟨trivial, a48943, trivial⟩

theorem a48945 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1223.g48945 ⟨trivial, trivial, trivial⟩

theorem a48946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1223.g48946 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48947 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1223.g48947 ⟨a48946, a48945, trivial⟩

theorem a48948 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1223.g48948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48949 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1223.g48949 ⟨a48948, a48947, trivial⟩

theorem a48950 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48950 ⟨trivial, a48949, trivial⟩

theorem a48951 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1223.g48951 ⟨trivial, trivial, trivial⟩

theorem a48952 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1223.g48952 ⟨trivial, a48951, trivial, trivial⟩

theorem a48953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1223.g48953 ⟨trivial, trivial, trivial, trivial⟩

theorem a48954 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1223.g48954 ⟨trivial, a48953, trivial⟩

theorem a48955 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1223.g48955 ⟨trivial, a48954, a48952, trivial⟩

theorem a48956 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1223.g48956 ⟨a48955, trivial⟩

theorem a48957 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1223.g48957 ⟨trivial, a48956, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48958 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1223.g48958 ⟨a48957, a48950, trivial, trivial, a48944, trivial⟩

theorem a48959 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1223.g48959 ⟨a48958, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
