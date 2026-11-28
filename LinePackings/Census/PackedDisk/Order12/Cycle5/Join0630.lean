module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2520
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2521
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2522
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2523
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0629

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a100800 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2520.g100800 ⟨trivial, trivial, trivial, a100799, trivial⟩

theorem a100801 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2520.g100801 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100802 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2520.g100802 ⟨trivial, a100801, trivial⟩

theorem a100803 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2520.g100803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100804 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2520.g100804 ⟨trivial, trivial, trivial, trivial⟩

theorem a100805 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2520.g100805 ⟨trivial, trivial, trivial, a100804, trivial⟩

theorem a100806 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2520.g100806 ⟨trivial, a100805, trivial⟩

theorem a100807 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2520.g100807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100808 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2520.g100808 ⟨a100807, a100806, a100803, a100802, trivial, trivial, trivial, a100800, trivial⟩

theorem a100809 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2520.g100809 ⟨a100808, trivial, a100796, trivial, trivial⟩

theorem a100810 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2520.g100810 ⟨trivial, trivial, trivial⟩

theorem a100811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2520.g100811 ⟨trivial, trivial, trivial, trivial⟩

theorem a100812 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2520.g100812 ⟨trivial, trivial, a100811, trivial⟩

theorem a100813 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2520.g100813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100814 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2520.g100814 ⟨a100813, trivial, trivial, trivial⟩

theorem a100815 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2520.g100815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100816 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2520.g100816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100815, trivial⟩

theorem a100817 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2520.g100817 ⟨a100816, trivial, a100814, trivial⟩

theorem a100818 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2520.g100818 ⟨trivial, a100817, trivial⟩

theorem a100819 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2520.g100819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100820 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2520.g100820 ⟨trivial, trivial, trivial, trivial⟩

theorem a100821 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2520.g100821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100822 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2520.g100822 ⟨trivial, a100821, trivial⟩

theorem a100823 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2520.g100823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100824 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2520.g100824 ⟨a100823, a100822, trivial, a100820, trivial, trivial, trivial, a100819, trivial⟩

theorem a100825 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2520.g100825 ⟨a100824, a100818, a100812, trivial, trivial⟩

theorem a100826 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2520.g100826 ⟨trivial, a100825, trivial⟩

theorem a100827 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2520.g100827 ⟨trivial, trivial, trivial, trivial⟩

theorem a100828 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2520.g100828 ⟨a100827, a100826, trivial⟩

theorem a100829 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2520.g100829 ⟨trivial, trivial, trivial⟩

theorem a100830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2520.g100830 ⟨trivial, a100829, trivial, trivial, trivial⟩

theorem a100831 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2520.g100831 ⟨trivial, trivial, a100830, trivial⟩

theorem a100832 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2520.g100832 ⟨trivial, trivial, trivial, trivial⟩

theorem a100833 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2520.g100833 ⟨trivial, trivial, trivial, a100832, trivial⟩

theorem a100834 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2520.g100834 ⟨trivial, trivial, trivial, trivial⟩

theorem a100835 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2520.g100835 ⟨trivial, trivial, trivial, trivial⟩

theorem a100836 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2520.g100836 ⟨trivial, a100835, trivial⟩

theorem a100837 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2520.g100837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100838 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2520.g100838 ⟨a100837, a100836, trivial, a100834, trivial, trivial, trivial, a100833, trivial⟩

theorem a100839 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2520.g100839 ⟨a100838, a100831, trivial, trivial⟩

theorem a100840 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2521.g100840 ⟨a100839, trivial⟩

theorem a100841 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2521.g100841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100842 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100842 ⟨trivial, a100841, trivial⟩

theorem a100843 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2521.g100843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100844 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2521.g100844 ⟨a100843, a100842, trivial, trivial, trivial, trivial⟩

theorem a100845 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2521.g100845 ⟨trivial, trivial, trivial⟩

theorem a100846 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2521.g100846 ⟨trivial, a100845, trivial, trivial, trivial, trivial⟩

theorem a100847 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100847 ⟨trivial, a100846, trivial⟩

theorem a100848 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100848 ⟨trivial, a100847, trivial⟩

theorem a100849 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2521.g100849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100850 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2521.g100850 ⟨a100849, trivial⟩

theorem a100851 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 318 Block2521.g100851 ⟨trivial, a100850, a100848, trivial, trivial, trivial, trivial, trivial, a100844, trivial⟩

theorem a100852 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2521.g100852 ⟨a100851, a100840, a100828, a100810, trivial, trivial, a100809, trivial⟩

theorem a100853 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2521.g100853 ⟨a100852, a100794, trivial, trivial⟩

theorem a100854 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2521.g100854 ⟨trivial, trivial, trivial, trivial⟩

theorem a100855 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100855 ⟨trivial, a100854, trivial⟩

theorem a100856 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100856 ⟨trivial, a100855, trivial⟩

theorem a100857 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2521.g100857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100858 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2521.g100858 ⟨a100857, a100856, trivial, trivial⟩

theorem a100859 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2521.g100859 ⟨a100858, trivial⟩

theorem a100860 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100860 ⟨trivial, a100859, trivial⟩

theorem a100861 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2521.g100861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100862 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2521.g100862 ⟨a100861, trivial⟩

theorem a100863 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100863 ⟨trivial, a100862, trivial⟩

theorem a100864 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2521.g100864 ⟨trivial, a100863, trivial, trivial, trivial, trivial, trivial⟩

theorem a100865 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2521.g100865 ⟨a100864, a100860, trivial, trivial⟩

theorem a100866 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100866 ⟨trivial, a100865, trivial⟩

theorem a100867 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2521.g100867 ⟨a100866, a100853, trivial⟩

theorem a100868 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2521.g100868 ⟨trivial, trivial, trivial⟩

theorem a100869 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2521.g100869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100870 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2521.g100870 ⟨a100869, a100868, trivial, trivial⟩

theorem a100871 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2521.g100871 ⟨trivial, trivial, trivial, trivial⟩

theorem a100872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100872 ⟨trivial, a100871, trivial⟩

theorem a100873 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100873 ⟨trivial, a100872, trivial⟩

theorem a100874 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2521.g100874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100875 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2521.g100875 ⟨a100874, a100873, trivial, trivial⟩

theorem a100876 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100876 ⟨trivial, a100875, trivial⟩

theorem a100877 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2521.g100877 ⟨trivial, a100876, trivial, a100870, trivial⟩

theorem a100878 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2521.g100878 ⟨trivial, trivial, trivial, trivial⟩

theorem a100879 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2521.g100879 ⟨trivial, a100878, trivial⟩

theorem a100880 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2522.g100880 ⟨trivial, a100879, trivial⟩

theorem a100881 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2522.g100881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100882 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2522.g100882 ⟨a100881, a100880, trivial, trivial⟩

theorem a100883 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2522.g100883 ⟨trivial, a100882, trivial⟩

theorem a100884 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2522.g100884 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100885 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2522.g100885 ⟨a100884, a100883, trivial, a100877, trivial⟩

theorem a100886 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2522.g100886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100887 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2522.g100887 ⟨a100886, trivial, trivial, trivial⟩

theorem a100888 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2522.g100888 ⟨trivial, trivial, trivial, trivial⟩

theorem a100889 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2522.g100889 ⟨trivial, a100888, trivial⟩

theorem a100890 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2522.g100890 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2522.g100891 ⟨a100890, a100889, trivial, trivial, a100887, trivial⟩

theorem a100892 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2522.g100892 ⟨trivial, trivial, trivial, trivial⟩

theorem a100893 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2522.g100893 ⟨trivial, trivial, trivial, trivial, trivial, a100892, trivial⟩

theorem a100894 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2522.g100894 ⟨a100893, a100891, trivial⟩

theorem a100895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2522.g100895 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2522.g100896 ⟨trivial, a100895, trivial⟩

theorem a100897 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2522.g100897 ⟨trivial, a100896, trivial, trivial⟩

theorem a100898 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2522.g100898 ⟨trivial, trivial, trivial, trivial⟩

theorem a100899 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2522.g100899 ⟨trivial, trivial, trivial, a100898, trivial⟩

theorem a100900 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2522.g100900 ⟨trivial, a100899, trivial⟩

theorem a100901 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2522.g100901 ⟨trivial, trivial, trivial, trivial⟩

theorem a100902 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2522.g100902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100901, trivial⟩

theorem a100903 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2522.g100903 ⟨a100902, trivial, a100900, a100897, trivial⟩

theorem a100904 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2522.g100904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100905 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2522.g100905 ⟨trivial, trivial, trivial, trivial, a100904, trivial⟩

theorem a100906 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2522.g100906 ⟨trivial, trivial, a100905, trivial⟩

theorem a100907 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2522.g100907 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100908 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2522.g100908 ⟨trivial, trivial, trivial, trivial⟩

theorem a100909 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2522.g100909 ⟨trivial, a100908, trivial⟩

theorem a100910 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2522.g100910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100911 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1022 Block2522.g100911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a100910, trivial⟩

theorem a100912 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2522.g100912 ⟨a100911, a100909, a100907, a100906, trivial, trivial, trivial, a100903, trivial⟩

theorem a100913 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2522.g100913 ⟨a100912, a100894, trivial, trivial⟩

theorem a100914 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2522.g100914 ⟨trivial, trivial, trivial, trivial⟩

theorem a100915 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2522.g100915 ⟨trivial, a100914, trivial⟩

theorem a100916 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2522.g100916 ⟨a100915, a100913, trivial⟩

theorem a100917 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2522.g100917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100918 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2522.g100918 ⟨trivial, a100917, trivial⟩

theorem a100919 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2522.g100919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100920 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2523.g100920 ⟨a100919, trivial, a100918, trivial, trivial⟩

theorem a100921 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2523.g100921 ⟨trivial, trivial, trivial, trivial⟩

theorem a100922 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2523.g100922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100923 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2523.g100923 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100924 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100924 ⟨trivial, a100923, trivial⟩

theorem a100925 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2523.g100925 ⟨trivial, a100924, trivial, a100922, trivial⟩

theorem a100926 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2523.g100926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100927 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100927 ⟨trivial, a100926, trivial⟩

theorem a100928 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2523.g100928 ⟨trivial, a100927, trivial, a100925, trivial⟩

theorem a100929 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2523.g100929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100930 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2523.g100930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100931 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2523.g100931 ⟨trivial, trivial, a100930, trivial⟩

theorem a100932 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2523.g100932 ⟨trivial, trivial, trivial⟩

theorem a100933 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2523.g100933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100934 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2523.g100934 ⟨a100933, a100932, trivial, trivial⟩

theorem a100935 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100935 ⟨trivial, a100934, trivial⟩

theorem a100936 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2523.g100936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100937 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2523.g100937 ⟨a100936, a100935, a100931, trivial, trivial⟩

theorem a100938 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100938 ⟨trivial, a100937, trivial⟩

theorem a100939 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2523.g100939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100940 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1022 Block2523.g100940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a100939, trivial⟩

theorem a100941 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 70 Block2523.g100941 ⟨a100940, a100938, trivial, a100929, a100928, a100921, trivial, trivial, a100920, trivial⟩

theorem a100942 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2523.g100942 ⟨a100941, a100916, a100885, trivial, trivial⟩

theorem a100943 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2523.g100943 ⟨trivial, trivial, trivial, trivial⟩

theorem a100944 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100944 ⟨trivial, a100943, trivial⟩

theorem a100945 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2523.g100945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100946 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2523.g100946 ⟨a100945, trivial, a100944, trivial, trivial⟩

theorem a100947 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100947 ⟨trivial, a100946, trivial⟩

theorem a100948 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2523.g100948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100949 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100949 ⟨trivial, a100948, trivial⟩

theorem a100950 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2523.g100950 ⟨trivial, a100949, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100951 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2523.g100951 ⟨a100950, a100947, trivial, trivial, trivial⟩

theorem a100952 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2523.g100952 ⟨trivial, trivial, trivial, trivial⟩

theorem a100953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2523.g100953 ⟨trivial, trivial, trivial, trivial⟩

theorem a100954 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100954 ⟨trivial, a100953, trivial⟩

theorem a100955 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2523.g100955 ⟨trivial, a100954, a100952, trivial⟩

theorem a100956 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2523.g100956 ⟨trivial, a100955, trivial⟩

theorem a100957 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2523.g100957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100958 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2523.g100958 ⟨a100957, trivial, trivial, trivial, trivial⟩

theorem a100959 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2523.g100959 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
