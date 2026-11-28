module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0720
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0721
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0722
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0723
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0179

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a28800 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28800 ⟨trivial, a28799, trivial⟩

theorem a28801 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0720.g28801 ⟨trivial, a28800, trivial, trivial, trivial, trivial, trivial, a28798, trivial⟩

theorem a28802 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0720.g28802 ⟨a28801, a28797, trivial, trivial, trivial⟩

theorem a28803 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28803 ⟨trivial, a28802, trivial⟩

theorem a28804 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0720.g28804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28805 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0720.g28805 ⟨trivial, trivial, trivial, a28804, trivial⟩

theorem a28806 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0720.g28806 ⟨trivial, trivial, trivial, a28805, trivial⟩

theorem a28807 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28807 ⟨trivial, a28806, trivial⟩

theorem a28808 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0720.g28808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28809 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0720.g28809 ⟨a28808, a28807, trivial, trivial, trivial⟩

theorem a28810 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0720.g28810 ⟨trivial, trivial, trivial⟩

theorem a28811 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0720.g28811 ⟨trivial, a28810, trivial, trivial, trivial⟩

theorem a28812 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0720.g28812 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28813 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0720.g28813 ⟨trivial, trivial, trivial, a28812, trivial⟩

theorem a28814 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28814 ⟨trivial, a28813, trivial⟩

theorem a28815 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0720.g28815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28816 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0720.g28816 ⟨a28815, a28814, trivial, trivial, trivial, trivial⟩

theorem a28817 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28817 ⟨trivial, a28816, trivial⟩

theorem a28818 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0720.g28818 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28819 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0720.g28819 ⟨a28818, a28817, trivial, a28811, trivial, trivial, a28809, trivial⟩

theorem a28820 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0720.g28820 ⟨a28819, a28803, a28791, a28785, trivial, trivial⟩

theorem a28821 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0720.g28821 ⟨a28820, a28783, trivial⟩

theorem a28822 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0720.g28822 ⟨trivial, trivial, trivial⟩

theorem a28823 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0720.g28823 ⟨trivial, trivial, trivial, trivial, a28822, trivial⟩

theorem a28824 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0720.g28824 ⟨a28823, trivial, trivial, trivial, trivial⟩

theorem a28825 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28825 ⟨trivial, a28824, trivial⟩

theorem a28826 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28826 ⟨trivial, a28825, trivial⟩

theorem a28827 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0720.g28827 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28828 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0720.g28828 ⟨a28827, trivial, trivial⟩

theorem a28829 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28829 ⟨trivial, a28828, trivial⟩

theorem a28830 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0720.g28830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28831 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0720.g28831 ⟨a28830, a28829, a28826, trivial⟩

theorem a28832 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0720.g28832 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28833 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28833 ⟨trivial, a28832, trivial⟩

theorem a28834 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28834 ⟨trivial, a28833, trivial⟩

theorem a28835 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0720.g28835 ⟨trivial, trivial, trivial, trivial⟩

theorem a28836 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0720.g28836 ⟨trivial, a28835, trivial⟩

theorem a28837 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0720.g28837 ⟨trivial, a28836, a28834, trivial⟩

theorem a28838 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0720.g28838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28839 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0720.g28839 ⟨a28838, trivial, trivial, trivial, trivial, trivial⟩

theorem a28840 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28840 ⟨trivial, a28839, trivial⟩

theorem a28841 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28841 ⟨trivial, a28840, trivial⟩

theorem a28842 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0721.g28842 ⟨trivial, trivial, trivial, trivial⟩

theorem a28843 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28843 ⟨trivial, a28842, trivial⟩

theorem a28844 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0721.g28844 ⟨trivial, trivial, trivial⟩

theorem a28845 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0721.g28845 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28846 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28846 ⟨trivial, a28845, trivial⟩

theorem a28847 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0721.g28847 ⟨trivial, trivial, trivial, trivial, trivial, a28846, trivial⟩

theorem a28848 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0721.g28848 ⟨a28847, trivial, a28844, a28843, trivial⟩

theorem a28849 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28849 ⟨trivial, a28848, trivial⟩

theorem a28850 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0721.g28850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28851 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0721.g28851 ⟨trivial, trivial, trivial, trivial⟩

theorem a28852 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0721.g28852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28853 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28853 ⟨trivial, a28852, trivial⟩

theorem a28854 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28854 ⟨trivial, a28853, trivial⟩

theorem a28855 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0721.g28855 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28856 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28856 ⟨trivial, a28855, trivial⟩

theorem a28857 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0721.g28857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28858 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0721.g28858 ⟨a28857, a28856, a28854, a28851, trivial, trivial, a28850, trivial⟩

theorem a28859 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0721.g28859 ⟨a28858, a28849, a28841, a28837, trivial, trivial, trivial⟩

theorem a28860 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0721.g28860 ⟨a28859, a28831, trivial, trivial⟩

theorem a28861 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0721.g28861 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28862 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28862 ⟨trivial, a28861, trivial⟩

theorem a28863 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0721.g28863 ⟨trivial, a28862, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28864 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0721.g28864 ⟨a28863, trivial, trivial, trivial⟩

theorem a28865 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0721.g28865 ⟨trivial, trivial, trivial⟩

theorem a28866 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0721.g28866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28867 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28867 ⟨trivial, a28866, trivial⟩

theorem a28868 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0721.g28868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28869 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0721.g28869 ⟨a28868, a28867, trivial, trivial⟩

theorem a28870 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28870 ⟨trivial, a28869, trivial⟩

theorem a28871 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28871 ⟨trivial, a28870, trivial⟩

theorem a28872 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0721.g28872 ⟨trivial, trivial, trivial, trivial⟩

theorem a28873 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28873 ⟨trivial, a28872, trivial⟩

theorem a28874 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0721.g28874 ⟨trivial, a28873, a28871, trivial⟩

theorem a28875 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0721.g28875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28876 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0721.g28876 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28877 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28877 ⟨trivial, a28876, trivial⟩

theorem a28878 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0721.g28878 ⟨trivial, a28877, trivial⟩

theorem a28879 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0721.g28879 ⟨trivial, trivial, a28878, trivial⟩

theorem a28880 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0722.g28880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28881 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28881 ⟨trivial, a28880, trivial⟩

theorem a28882 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28882 ⟨trivial, a28881, trivial⟩

theorem a28883 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0722.g28883 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28884 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28884 ⟨trivial, a28883, trivial⟩

theorem a28885 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0722.g28885 ⟨trivial, a28884, trivial, trivial, trivial, trivial⟩

theorem a28886 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28886 ⟨trivial, a28885, trivial⟩

theorem a28887 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0722.g28887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28888 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0722.g28888 ⟨a28887, a28886, a28882, a28879, trivial, trivial, trivial, a28875, trivial⟩

theorem a28889 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0722.g28889 ⟨a28888, a28874, a28865, trivial, a28864, trivial⟩

theorem a28890 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0722.g28890 ⟨a28889, a28860, trivial⟩

theorem a28891 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0722.g28891 ⟨trivial, trivial, trivial, trivial⟩

theorem a28892 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28892 ⟨trivial, a28891, trivial⟩

theorem a28893 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28893 ⟨trivial, a28892, trivial⟩

theorem a28894 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0722.g28894 ⟨a28893, a28890, trivial⟩

theorem a28895 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0722.g28895 ⟨trivial, trivial, trivial, trivial⟩

theorem a28896 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0722.g28896 ⟨trivial, trivial, trivial, a28895, trivial⟩

theorem a28897 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0722.g28897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28898 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0722.g28898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28899 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28899 ⟨trivial, a28898, trivial⟩

theorem a28900 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0722.g28900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28901 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 27 Block0722.g28901 ⟨a28900, a28899, trivial, trivial, a28897, trivial, trivial, trivial⟩

theorem a28902 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0722.g28902 ⟨a28901, a28896, trivial, trivial⟩

theorem a28903 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0722.g28903 ⟨trivial, trivial, trivial, trivial⟩

theorem a28904 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0722.g28904 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28905 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0722.g28905 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28906 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28906 ⟨trivial, a28905, trivial⟩

theorem a28907 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0722.g28907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28908 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0722.g28908 ⟨a28907, a28906, trivial, a28904, trivial, trivial, a28903, trivial⟩

theorem a28909 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0722.g28909 ⟨a28908, a28902, trivial⟩

theorem a28910 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0722.g28910 ⟨trivial, trivial, trivial, trivial⟩

theorem a28911 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28911 ⟨trivial, a28910, trivial⟩

theorem a28912 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0722.g28912 ⟨trivial, a28911, trivial, trivial⟩

theorem a28913 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0722.g28913 ⟨trivial, trivial, trivial, trivial⟩

theorem a28914 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0722.g28914 ⟨trivial, trivial, trivial, a28913, trivial⟩

theorem a28915 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0722.g28915 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28916 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0722.g28916 ⟨trivial, a28915, trivial⟩

theorem a28917 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0722.g28917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28918 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0722.g28918 ⟨a28917, a28916, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28919 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0722.g28919 ⟨a28918, a28914, trivial, trivial⟩

theorem a28920 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0723.g28920 ⟨trivial, trivial, trivial, trivial⟩

theorem a28921 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0723.g28921 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28922 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0723.g28922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28923 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28923 ⟨trivial, a28922, trivial⟩

theorem a28924 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0723.g28924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28925 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0723.g28925 ⟨a28924, a28923, trivial, trivial, trivial, trivial, trivial, a28921, trivial⟩

theorem a28926 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0723.g28926 ⟨a28925, a28920, trivial, trivial⟩

theorem a28927 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28927 ⟨trivial, a28926, trivial⟩

theorem a28928 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0723.g28928 ⟨trivial, trivial, trivial, trivial⟩

theorem a28929 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0723.g28929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28930 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0723.g28930 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28931 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28931 ⟨trivial, a28930, trivial⟩

theorem a28932 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0723.g28932 ⟨trivial, a28931, trivial, trivial, trivial⟩

theorem a28933 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28933 ⟨trivial, a28932, trivial⟩

theorem a28934 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0723.g28934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28935 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0723.g28935 ⟨a28934, a28933, trivial, a28929, trivial, trivial, a28928, trivial⟩

theorem a28936 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0723.g28936 ⟨a28935, a28927, a28919, trivial⟩

theorem a28937 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28937 ⟨trivial, a28936, trivial⟩

theorem a28938 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0723.g28938 ⟨trivial, trivial, trivial, trivial⟩

theorem a28939 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0723.g28939 ⟨trivial, trivial, trivial, trivial⟩

theorem a28940 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28940 ⟨trivial, a28939, trivial⟩

theorem a28941 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0723.g28941 ⟨trivial, a28940, a28938, trivial⟩

theorem a28942 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0723.g28942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28943 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0723.g28943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28944 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0723.g28944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28945 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0723.g28945 ⟨a28944, trivial, trivial, trivial, trivial⟩

theorem a28946 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28946 ⟨trivial, a28945, trivial⟩

theorem a28947 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0723.g28947 ⟨trivial, a28946, trivial, a28943, trivial⟩

theorem a28948 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28948 ⟨trivial, a28947, trivial⟩

theorem a28949 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0723.g28949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28950 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0723.g28950 ⟨a28949, a28948, trivial, a28942, trivial, trivial, trivial, a28941, trivial⟩

theorem a28951 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 10 Block0723.g28951 ⟨a28950, a28937, trivial, a28912, trivial, a28909, trivial⟩

theorem a28952 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0723.g28952 ⟨a28951, a28894, a28821, trivial⟩

theorem a28953 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0723.g28953 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28954 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0723.g28954 ⟨a28953, trivial, trivial⟩

theorem a28955 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0723.g28955 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28956 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0723.g28956 ⟨a28955, a28954, trivial⟩

theorem a28957 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0723.g28957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28958 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0723.g28958 ⟨a28957, trivial, trivial, trivial⟩

theorem a28959 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0723.g28959 ⟨trivial, a28958, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
