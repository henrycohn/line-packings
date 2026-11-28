module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0320
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0321
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0322
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0323
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0079

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a12800 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0320.g12800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12801 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0320.g12801 ⟨a12800, trivial, trivial, trivial, trivial, a12799, trivial⟩

theorem a12802 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0320.g12802 ⟨a12801, trivial, a12798, trivial⟩

theorem a12803 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12803 ⟨trivial, a12802, trivial⟩

theorem a12804 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0320.g12804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12805 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0320.g12805 ⟨a12804, trivial, trivial, trivial⟩

theorem a12806 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0320.g12806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12807 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0320.g12807 ⟨a12806, trivial, trivial, trivial, trivial⟩

theorem a12808 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12808 ⟨trivial, a12807, trivial⟩

theorem a12809 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0320.g12809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12810 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0320.g12810 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12811 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12811 ⟨trivial, a12810, trivial⟩

theorem a12812 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0320.g12812 ⟨trivial, a12811, trivial, trivial, a12809, trivial⟩

theorem a12813 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0320.g12813 ⟨a12812, a12808, trivial, trivial, a12805, trivial⟩

theorem a12814 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0320.g12814 ⟨a12813, a12803, a12797, trivial⟩

theorem a12815 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0320.g12815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12816 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0320.g12816 ⟨a12815, trivial, trivial, trivial⟩

theorem a12817 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12817 ⟨trivial, a12816, trivial⟩

theorem a12818 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0320.g12818 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12819 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0320.g12819 ⟨a12818, a12817, trivial, trivial, trivial⟩

theorem a12820 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0320.g12820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12821 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12821 ⟨trivial, a12820, trivial⟩

theorem a12822 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0320.g12822 ⟨trivial, a12821, trivial, trivial, trivial⟩

theorem a12823 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12823 ⟨trivial, a12822, trivial⟩

theorem a12824 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0320.g12824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12825 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0320.g12825 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12826 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12826 ⟨trivial, a12825, trivial⟩

theorem a12827 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0320.g12827 ⟨trivial, a12826, trivial, trivial, trivial, a12824, trivial⟩

theorem a12828 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0320.g12828 ⟨a12827, a12823, trivial, trivial, a12819, trivial⟩

theorem a12829 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0320.g12829 ⟨a12828, a12814, trivial⟩

theorem a12830 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0320.g12830 ⟨trivial, trivial, trivial, trivial⟩

theorem a12831 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12831 ⟨trivial, a12830, trivial⟩

theorem a12832 : GoodAt (mkPar 10 4) tab10 [1, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12832 ⟨trivial, a12831, trivial⟩

theorem a12833 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0320.g12833 ⟨a12832, a12829, trivial⟩

theorem a12834 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0320.g12834 ⟨trivial, trivial, trivial, trivial⟩

theorem a12835 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12835 ⟨trivial, a12834, trivial⟩

theorem a12836 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0320.g12836 ⟨trivial, trivial, trivial, trivial⟩

theorem a12837 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12837 ⟨trivial, a12836, trivial⟩

theorem a12838 : GoodAt (mkPar 10 4) tab10 [2, 2, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0320.g12838 ⟨trivial, a12837, trivial⟩

theorem a12839 : GoodAt (mkPar 10 4) tab10 [2, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0320.g12839 ⟨trivial, a12838, trivial, a12835, trivial⟩

theorem a12840 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0321.g12840 ⟨a12839, a12833, a12793, trivial⟩

theorem a12841 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0321.g12841 ⟨trivial, trivial, trivial, trivial⟩

theorem a12842 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12842 ⟨trivial, a12841, trivial⟩

theorem a12843 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0321.g12843 ⟨a12842, trivial⟩

theorem a12844 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0321.g12844 ⟨trivial, trivial, trivial, trivial⟩

theorem a12845 : GoodAt (mkPar 10 4) tab10 [1, 1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12845 ⟨trivial, a12844, trivial⟩

theorem a12846 : GoodAt (mkPar 10 4) tab10 [1, 4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0321.g12846 ⟨trivial, a12845, trivial, trivial⟩

theorem a12847 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0321.g12847 ⟨a12846, a12843, trivial⟩

theorem a12848 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0321.g12848 ⟨trivial, trivial, trivial⟩

theorem a12849 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0321.g12849 ⟨trivial, trivial, a12848, trivial⟩

theorem a12850 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0321.g12850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12851 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0321.g12851 ⟨a12850, trivial, trivial, trivial, trivial⟩

theorem a12852 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12852 ⟨trivial, a12851, trivial⟩

theorem a12853 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0321.g12853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12854 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0321.g12854 ⟨a12853, a12852, trivial, trivial, trivial, trivial⟩

theorem a12855 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0321.g12855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12856 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0321.g12856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12857 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12857 ⟨trivial, a12856, trivial⟩

theorem a12858 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0321.g12858 ⟨trivial, a12857, trivial, trivial, trivial, trivial, a12855, trivial⟩

theorem a12859 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0321.g12859 ⟨a12858, a12854, trivial⟩

theorem a12860 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12860 ⟨trivial, a12859, trivial⟩

theorem a12861 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0321.g12861 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12862 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12862 ⟨trivial, a12861, trivial⟩

theorem a12863 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0321.g12863 ⟨trivial, trivial, trivial, trivial⟩

theorem a12864 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0321.g12864 ⟨trivial, trivial, a12863, trivial⟩

theorem a12865 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0321.g12865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12866 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0321.g12866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12867 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12867 ⟨trivial, a12866, trivial⟩

theorem a12868 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0321.g12868 ⟨trivial, a12867, a12865, trivial⟩

theorem a12869 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12869 ⟨trivial, a12868, trivial⟩

theorem a12870 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0321.g12870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12871 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0321.g12871 ⟨a12870, a12869, a12864, trivial, a12862, trivial⟩

theorem a12872 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0321.g12872 ⟨a12871, a12860, a12849, trivial⟩

theorem a12873 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0321.g12873 ⟨a12872, trivial⟩

theorem a12874 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0321.g12874 ⟨trivial, trivial, trivial⟩

theorem a12875 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0321.g12875 ⟨trivial, trivial, trivial⟩

theorem a12876 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0321.g12876 ⟨trivial, a12875, trivial⟩

theorem a12877 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0321.g12877 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12878 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0321.g12878 ⟨a12877, a12876, trivial, trivial, trivial⟩

theorem a12879 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0321.g12879 ⟨a12878, a12874, trivial, trivial⟩

theorem a12880 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0322.g12880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12881 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0322.g12881 ⟨a12880, trivial, trivial, trivial, trivial⟩

theorem a12882 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0322.g12882 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12883 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12883 ⟨trivial, a12882, trivial⟩

theorem a12884 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12884 ⟨trivial, a12883, trivial⟩

theorem a12885 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0322.g12885 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12886 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0322.g12886 ⟨trivial, trivial, trivial⟩

theorem a12887 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0322.g12887 ⟨trivial, a12886, trivial, trivial, trivial, a12885, trivial⟩

theorem a12888 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0322.g12888 ⟨a12887, a12884, trivial, trivial, a12881, trivial⟩

theorem a12889 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0322.g12889 ⟨a12888, a12879, trivial⟩

theorem a12890 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0322.g12890 ⟨trivial, trivial, trivial, trivial⟩

theorem a12891 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0322.g12891 ⟨a12890, trivial⟩

theorem a12892 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0322.g12892 ⟨trivial, trivial, trivial, trivial, trivial, a12891, trivial⟩

theorem a12893 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0322.g12893 ⟨a12892, trivial, trivial, trivial, trivial⟩

theorem a12894 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0322.g12894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12895 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0322.g12895 ⟨a12894, trivial, trivial, trivial, trivial⟩

theorem a12896 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12896 ⟨trivial, a12895, trivial⟩

theorem a12897 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0322.g12897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12898 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0322.g12898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12899 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12899 ⟨trivial, a12898, trivial⟩

theorem a12900 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0322.g12900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12901 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0322.g12901 ⟨a12900, a12899, trivial, trivial, trivial, a12897, trivial⟩

theorem a12902 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0322.g12902 ⟨a12901, a12896, a12893, trivial⟩

theorem a12903 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0322.g12903 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12904 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0322.g12904 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12905 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12905 ⟨trivial, a12904, trivial⟩

theorem a12906 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0322.g12906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12907 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0322.g12907 ⟨a12906, a12905, a12903, trivial⟩

theorem a12908 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12908 ⟨trivial, a12907, trivial⟩

theorem a12909 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12909 ⟨trivial, a12908, trivial⟩

theorem a12910 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0322.g12910 ⟨trivial, trivial, trivial⟩

theorem a12911 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12911 ⟨trivial, a12910, trivial⟩

theorem a12912 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0322.g12912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12913 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0322.g12913 ⟨a12912, a12911, trivial, trivial, trivial, trivial⟩

theorem a12914 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0322.g12914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12915 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0322.g12915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12916 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12916 ⟨trivial, a12915, trivial⟩

theorem a12917 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0322.g12917 ⟨trivial, a12916, trivial, trivial, trivial, trivial, a12914, trivial⟩

theorem a12918 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0322.g12918 ⟨a12917, a12913, trivial⟩

theorem a12919 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0322.g12919 ⟨trivial, a12918, trivial⟩

theorem a12920 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0323.g12920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12921 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0323.g12921 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12922 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12922 ⟨trivial, a12921, trivial⟩

theorem a12923 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0323.g12923 ⟨trivial, a12922, trivial, a12920, trivial⟩

theorem a12924 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0323.g12924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12925 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12925 ⟨trivial, a12924, trivial⟩

theorem a12926 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12926 ⟨trivial, a12925, trivial⟩

theorem a12927 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0323.g12927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12928 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0323.g12928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12929 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12929 ⟨trivial, a12928, trivial⟩

theorem a12930 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0323.g12930 ⟨trivial, a12929, a12927, trivial⟩

theorem a12931 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12931 ⟨trivial, a12930, trivial⟩

theorem a12932 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0323.g12932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12933 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0323.g12933 ⟨a12932, a12931, a12926, trivial, trivial, trivial, a12923, trivial⟩

theorem a12934 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0323.g12934 ⟨a12933, a12919, a12909, trivial, trivial, a12902, trivial⟩

theorem a12935 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0323.g12935 ⟨a12934, a12889, trivial⟩

theorem a12936 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0323.g12936 ⟨trivial, trivial, trivial⟩

theorem a12937 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0323.g12937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12938 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0323.g12938 ⟨a12937, a12936, trivial⟩

theorem a12939 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12939 ⟨trivial, a12938, trivial⟩

theorem a12940 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0323.g12940 ⟨a12939, a12935, trivial⟩

theorem a12941 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0323.g12941 ⟨trivial, trivial, trivial, trivial⟩

theorem a12942 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0323.g12942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12943 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12943 ⟨trivial, a12942, trivial⟩

theorem a12944 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0323.g12944 ⟨trivial, a12943, trivial, trivial, trivial, trivial⟩

theorem a12945 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0323.g12945 ⟨a12944, a12941, trivial, trivial⟩

theorem a12946 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0323.g12946 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12947 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0323.g12947 ⟨a12946, a12945, trivial⟩

theorem a12948 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0323.g12948 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12949 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0323.g12949 ⟨trivial, trivial, a12948, trivial⟩

theorem a12950 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0323.g12950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12951 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0323.g12951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12952 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0323.g12952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12953 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12953 ⟨trivial, a12952, trivial⟩

theorem a12954 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0323.g12954 ⟨trivial, a12953, trivial, trivial, trivial, trivial⟩

theorem a12955 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12955 ⟨trivial, a12954, trivial⟩

theorem a12956 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0323.g12956 ⟨trivial, a12955, trivial⟩

theorem a12957 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0323.g12957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12958 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0323.g12958 ⟨a12957, a12956, a12951, a12950, trivial, trivial, a12949, trivial⟩

theorem a12959 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0323.g12959 ⟨a12958, a12947, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
