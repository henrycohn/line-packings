module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2120
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2121
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2122
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2123
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0529

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a84800 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2120.g84800 ⟨trivial, trivial, trivial, trivial⟩

theorem a84801 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84801 ⟨trivial, a84800, trivial⟩

theorem a84802 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2120.g84802 ⟨a84801, a84799, trivial⟩

theorem a84803 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2120.g84803 ⟨trivial, trivial, trivial, trivial⟩

theorem a84804 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84804 ⟨trivial, a84803, trivial⟩

theorem a84805 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2120.g84805 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84806 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2120.g84806 ⟨a84805, a84804, trivial⟩

theorem a84807 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84807 ⟨trivial, a84806, trivial⟩

theorem a84808 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2120.g84808 ⟨trivial, trivial, trivial, trivial⟩

theorem a84809 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84809 ⟨trivial, a84808, trivial⟩

theorem a84810 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2120.g84810 ⟨trivial, a84809, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84811 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2120.g84811 ⟨a84810, a84807, trivial, trivial⟩

theorem a84812 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2120.g84812 ⟨trivial, trivial, trivial, trivial⟩

theorem a84813 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2120.g84813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84814 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2120.g84814 ⟨a84813, trivial, trivial, trivial⟩

theorem a84815 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2120.g84815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84816 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2120.g84816 ⟨a84815, a84814, trivial⟩

theorem a84817 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2120.g84817 ⟨trivial, trivial, trivial, trivial⟩

theorem a84818 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2120.g84818 ⟨trivial, trivial, trivial, trivial, trivial, a84817, trivial⟩

theorem a84819 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2120.g84819 ⟨a84818, trivial, a84816, trivial⟩

theorem a84820 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84820 ⟨trivial, a84819, trivial⟩

theorem a84821 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2120.g84821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84822 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84822 ⟨trivial, a84821, trivial⟩

theorem a84823 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2120.g84823 ⟨trivial, a84822, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84824 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2120.g84824 ⟨a84823, a84820, a84812, trivial, trivial⟩

theorem a84825 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84825 ⟨trivial, a84824, trivial⟩

theorem a84826 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2120.g84826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84827 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2120.g84827 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84828 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2120.g84828 ⟨a84827, trivial⟩

theorem a84829 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2120.g84829 ⟨trivial, a84828, trivial, trivial⟩

theorem a84830 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2120.g84830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84831 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84831 ⟨trivial, a84830, trivial⟩

theorem a84832 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2120.g84832 ⟨trivial, a84831, trivial, trivial, trivial, trivial⟩

theorem a84833 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2120.g84833 ⟨trivial, a84832, trivial⟩

theorem a84834 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 86 Block2120.g84834 ⟨trivial, a84833, trivial, a84829, trivial, trivial, a84826, trivial⟩

theorem a84835 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2120.g84835 ⟨a84834, a84825, trivial, trivial, trivial, a84811, trivial⟩

theorem a84836 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2120.g84836 ⟨a84835, a84802, trivial, trivial, a84759, trivial⟩

theorem a84837 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2120.g84837 ⟨a84836, a84737, trivial⟩

theorem a84838 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2120.g84838 ⟨trivial, trivial, trivial, trivial⟩

theorem a84839 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2120.g84839 ⟨a84838, trivial⟩

theorem a84840 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2121.g84840 ⟨trivial, trivial, trivial, trivial⟩

theorem a84841 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2121.g84841 ⟨a84840, trivial⟩

theorem a84842 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2121.g84842 ⟨a84841, a84839, trivial, trivial, trivial⟩

theorem a84843 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2121.g84843 ⟨a84842, trivial, trivial⟩

theorem a84844 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84844 ⟨trivial, a84843, trivial⟩

theorem a84845 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84845 ⟨trivial, a84844, trivial⟩

theorem a84846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2121.g84846 ⟨trivial, trivial, trivial⟩

theorem a84847 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84847 ⟨trivial, a84846, trivial⟩

theorem a84848 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2121.g84848 ⟨trivial, trivial, trivial⟩

theorem a84849 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2121.g84849 ⟨trivial, trivial, trivial, trivial⟩

theorem a84850 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84850 ⟨trivial, a84849, trivial⟩

theorem a84851 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84851 ⟨trivial, a84850, trivial⟩

theorem a84852 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2121.g84852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84853 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2121.g84853 ⟨a84852, a84851, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84854 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2121.g84854 ⟨a84853, a84848, trivial, trivial, a84847, trivial⟩

theorem a84855 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2121.g84855 ⟨a84854, a84845, trivial⟩

theorem a84856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2121.g84856 ⟨trivial, trivial, trivial⟩

theorem a84857 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84857 ⟨trivial, a84856, trivial⟩

theorem a84858 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2121.g84858 ⟨trivial, trivial, trivial⟩

theorem a84859 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84859 ⟨trivial, a84858, trivial⟩

theorem a84860 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2121.g84860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84861 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2121.g84861 ⟨a84860, a84859, a84857, trivial⟩

theorem a84862 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2121.g84862 ⟨trivial, trivial, trivial⟩

theorem a84863 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84863 ⟨trivial, a84862, trivial⟩

theorem a84864 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2121.g84864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84865 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2121.g84865 ⟨a84864, a84863, trivial, trivial, a84861, trivial⟩

theorem a84866 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2121.g84866 ⟨a84865, a84855, trivial⟩

theorem a84867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2121.g84867 ⟨trivial, trivial, trivial⟩

theorem a84868 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2121.g84868 ⟨trivial, trivial, trivial, trivial⟩

theorem a84869 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2121.g84869 ⟨a84868, a84867, trivial⟩

theorem a84870 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2121.g84870 ⟨trivial, trivial, trivial, trivial⟩

theorem a84871 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84871 ⟨trivial, a84870, trivial⟩

theorem a84872 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2121.g84872 ⟨trivial, a84871, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2121.g84873 ⟨a84872, trivial, trivial, trivial, trivial, trivial⟩

theorem a84874 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2121.g84874 ⟨a84873, a84869, trivial⟩

theorem a84875 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2121.g84875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84876 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2121.g84876 ⟨a84875, trivial, trivial, trivial⟩

theorem a84877 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2121.g84877 ⟨trivial, trivial, trivial⟩

theorem a84878 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2121.g84878 ⟨trivial, a84877, trivial⟩

theorem a84879 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2121.g84879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84880 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2122.g84880 ⟨a84879, a84878, trivial, trivial, a84876, trivial⟩

theorem a84881 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2122.g84881 ⟨a84880, a84874, trivial⟩

theorem a84882 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84882 ⟨trivial, a84881, trivial⟩

theorem a84883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2122.g84883 ⟨trivial, trivial, trivial⟩

theorem a84884 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2122.g84884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84885 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2122.g84885 ⟨a84884, a84883, trivial⟩

theorem a84886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2122.g84886 ⟨trivial, trivial, trivial⟩

theorem a84887 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84887 ⟨trivial, a84886, trivial⟩

theorem a84888 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2122.g84888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84889 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2122.g84889 ⟨a84888, a84887, a84885, trivial⟩

theorem a84890 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2122.g84890 ⟨trivial, trivial, trivial, trivial⟩

theorem a84891 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84891 ⟨trivial, a84890, trivial⟩

theorem a84892 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2122.g84892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84893 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2122.g84893 ⟨a84892, a84891, trivial, trivial, trivial⟩

theorem a84894 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2122.g84894 ⟨trivial, trivial, trivial, trivial⟩

theorem a84895 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84895 ⟨trivial, a84894, trivial⟩

theorem a84896 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2122.g84896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2122.g84897 ⟨a84896, a84895, trivial, trivial, trivial⟩

theorem a84898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84898 ⟨trivial, a84897, trivial⟩

theorem a84899 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2122.g84899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84900 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2122.g84900 ⟨trivial, trivial, trivial, trivial, trivial, a84899, trivial⟩

theorem a84901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2122.g84901 ⟨a84900, a84898, a84893, trivial⟩

theorem a84902 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2122.g84902 ⟨a84901, trivial⟩

theorem a84903 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84903 ⟨trivial, a84902, trivial⟩

theorem a84904 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84904 ⟨trivial, a84903, trivial⟩

theorem a84905 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2122.g84905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84906 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2122.g84906 ⟨a84905, trivial, trivial⟩

theorem a84907 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84907 ⟨trivial, a84906, trivial⟩

theorem a84908 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2122.g84908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2122.g84909 ⟨a84908, a84907, trivial, trivial⟩

theorem a84910 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2122.g84910 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84911 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2122.g84911 ⟨a84910, a84909, trivial⟩

theorem a84912 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84912 ⟨trivial, a84911, trivial⟩

theorem a84913 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84913 ⟨trivial, a84912, trivial⟩

theorem a84914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2122.g84914 ⟨trivial, trivial, trivial⟩

theorem a84915 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2122.g84915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84916 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2122.g84916 ⟨a84915, a84914, trivial⟩

theorem a84917 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2122.g84917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84918 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2122.g84918 ⟨a84917, trivial, trivial⟩

theorem a84919 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2122.g84919 ⟨trivial, a84918, trivial⟩

theorem a84920 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2123.g84920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84921 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2123.g84921 ⟨a84920, a84919, a84916, trivial⟩

theorem a84922 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2123.g84922 ⟨trivial, a84921, trivial⟩

theorem a84923 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2123.g84923 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84924 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2123.g84924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84925 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2123.g84925 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2123.g84926 ⟨trivial, a84925, trivial⟩

theorem a84927 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2123.g84927 ⟨trivial, a84926, a84924, trivial⟩

theorem a84928 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2123.g84928 ⟨a84927, trivial⟩

theorem a84929 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2123.g84929 ⟨trivial, a84928, trivial⟩

theorem a84930 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2123.g84930 ⟨trivial, trivial, trivial, trivial⟩

theorem a84931 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2123.g84931 ⟨trivial, trivial, trivial, trivial⟩

theorem a84932 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2123.g84932 ⟨trivial, a84931, trivial⟩

theorem a84933 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2123.g84933 ⟨trivial, a84932, trivial, a84930, trivial⟩

theorem a84934 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2123.g84934 ⟨trivial, a84933, trivial⟩

theorem a84935 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2123.g84935 ⟨trivial, a84934, a84929, trivial, trivial, trivial, a84923, trivial⟩

theorem a84936 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2123.g84936 ⟨a84935, a84922, a84913, a84904, trivial, trivial, a84889, trivial⟩

theorem a84937 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2123.g84937 ⟨a84936, a84882, trivial, trivial, a84866, trivial⟩

theorem a84938 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2123.g84938 ⟨a84937, trivial, trivial⟩

theorem a84939 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2123.g84939 ⟨trivial, trivial, trivial⟩

theorem a84940 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2123.g84940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84941 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2123.g84941 ⟨a84940, trivial, trivial, trivial, trivial, trivial⟩

theorem a84942 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2123.g84942 ⟨a84941, a84939, trivial⟩

theorem a84943 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2123.g84943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2123.g84944 ⟨a84943, trivial, trivial, trivial⟩

theorem a84945 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2123.g84945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84946 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2123.g84946 ⟨a84945, trivial, trivial, trivial, a84944, trivial⟩

theorem a84947 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2123.g84947 ⟨a84946, a84942, trivial⟩

theorem a84948 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2123.g84948 ⟨trivial, a84947, trivial⟩

theorem a84949 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2123.g84949 ⟨trivial, trivial, trivial, trivial⟩

theorem a84950 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2123.g84950 ⟨trivial, trivial, trivial⟩

theorem a84951 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2123.g84951 ⟨trivial, trivial, a84950, trivial⟩

theorem a84952 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2123.g84952 ⟨trivial, a84951, trivial⟩

theorem a84953 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2123.g84953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84954 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2123.g84954 ⟨a84953, a84952, trivial, trivial, trivial, trivial, a84949, trivial⟩

theorem a84955 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2123.g84955 ⟨a84954, a84948, trivial, trivial⟩

theorem a84956 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2123.g84956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84957 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2123.g84957 ⟨a84956, trivial, trivial, trivial, trivial, trivial⟩

theorem a84958 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2123.g84958 ⟨a84957, trivial, trivial⟩

theorem a84959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2123.g84959 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
