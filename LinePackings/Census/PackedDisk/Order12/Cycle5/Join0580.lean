module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2320
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2321
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2322
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2323
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0579

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a92800 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2320.g92800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92799, trivial⟩

theorem a92801 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 118 Block2320.g92801 ⟨a92800, a92798, trivial, trivial, trivial, a92794, trivial, trivial, a92793, trivial⟩

theorem a92802 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2320.g92802 ⟨a92801, trivial, a92789, trivial, trivial⟩

theorem a92803 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2320.g92803 ⟨trivial, trivial, trivial⟩

theorem a92804 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92804 ⟨trivial, a92803, trivial⟩

theorem a92805 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2320.g92805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92806 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2320.g92806 ⟨a92805, a92804, trivial, trivial, trivial⟩

theorem a92807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2320.g92807 ⟨trivial, trivial, trivial⟩

theorem a92808 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92808 ⟨trivial, a92807, trivial⟩

theorem a92809 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2320.g92809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2320.g92810 ⟨a92809, a92808, trivial, trivial, trivial⟩

theorem a92811 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92811 ⟨trivial, a92810, trivial⟩

theorem a92812 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2320.g92812 ⟨trivial, a92811, a92806, trivial⟩

theorem a92813 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2320.g92813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92814 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2320.g92814 ⟨a92813, a92812, trivial⟩

theorem a92815 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2320.g92815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92816 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2320.g92816 ⟨a92815, trivial, trivial, trivial⟩

theorem a92817 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2320.g92817 ⟨trivial, trivial, trivial, trivial⟩

theorem a92818 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2320.g92818 ⟨trivial, trivial, trivial, trivial⟩

theorem a92819 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2320.g92819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a92818, trivial⟩

theorem a92820 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2320.g92820 ⟨a92819, a92817, trivial, trivial⟩

theorem a92821 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92821 ⟨trivial, a92820, trivial⟩

theorem a92822 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2320.g92822 ⟨trivial, a92821, a92816, trivial⟩

theorem a92823 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2320.g92823 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92824 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92824 ⟨trivial, a92823, trivial⟩

theorem a92825 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2320.g92825 ⟨trivial, trivial, trivial, trivial⟩

theorem a92826 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92826 ⟨trivial, a92825, trivial⟩

theorem a92827 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92827 ⟨trivial, a92826, trivial⟩

theorem a92828 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92828 ⟨trivial, a92827, trivial⟩

theorem a92829 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2320.g92829 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92830 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2320.g92830 ⟨trivial, trivial, trivial, a92829, trivial⟩

theorem a92831 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92831 ⟨trivial, a92830, trivial⟩

theorem a92832 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2320.g92832 ⟨trivial, trivial, a92831, trivial⟩

theorem a92833 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2320.g92833 ⟨trivial, trivial, trivial, trivial⟩

theorem a92834 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92834 ⟨trivial, a92833, trivial⟩

theorem a92835 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2320.g92835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92836 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2320.g92836 ⟨a92835, a92834, trivial, trivial, trivial, trivial, trivial, a92832, trivial⟩

theorem a92837 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2320.g92837 ⟨a92836, a92828, a92824, trivial, trivial⟩

theorem a92838 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2320.g92838 ⟨trivial, a92837, trivial⟩

theorem a92839 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2320.g92839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92840 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2321.g92840 ⟨trivial, trivial, a92839, trivial⟩

theorem a92841 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2321.g92841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92842 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92842 ⟨trivial, a92841, trivial⟩

theorem a92843 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2321.g92843 ⟨trivial, trivial, a92842, trivial⟩

theorem a92844 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92844 ⟨trivial, a92843, trivial⟩

theorem a92845 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2321.g92845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92846 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2321.g92846 ⟨a92845, a92844, trivial, a92840, trivial, trivial⟩

theorem a92847 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2321.g92847 ⟨trivial, trivial, trivial, trivial⟩

theorem a92848 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92848 ⟨trivial, a92847, trivial⟩

theorem a92849 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2321.g92849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92850 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92850 ⟨trivial, a92849, trivial⟩

theorem a92851 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2321.g92851 ⟨trivial, a92850, trivial, trivial⟩

theorem a92852 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2321.g92852 ⟨trivial, trivial, trivial, trivial⟩

theorem a92853 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92853 ⟨trivial, a92852, trivial⟩

theorem a92854 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2321.g92854 ⟨trivial, a92853, trivial, trivial, trivial, trivial⟩

theorem a92855 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92855 ⟨trivial, a92854, trivial⟩

theorem a92856 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2321.g92856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92857 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2321.g92857 ⟨a92856, a92855, a92851, a92848, trivial, trivial, trivial, trivial, a92846, trivial⟩

theorem a92858 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2321.g92858 ⟨a92857, a92838, a92822, a92814, trivial, trivial, trivial, a92802, trivial⟩

theorem a92859 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2321.g92859 ⟨a92858, a92781, a92778, trivial, trivial⟩

theorem a92860 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2321.g92860 ⟨trivial, trivial, trivial⟩

theorem a92861 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2321.g92861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92862 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2321.g92862 ⟨a92861, trivial, a92860, trivial, trivial⟩

theorem a92863 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92863 ⟨trivial, a92862, trivial⟩

theorem a92864 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2321.g92864 ⟨a92863, a92859, trivial⟩

theorem a92865 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2321.g92865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92866 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2321.g92866 ⟨trivial, trivial, a92865, trivial, trivial⟩

theorem a92867 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92867 ⟨trivial, a92866, trivial⟩

theorem a92868 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2321.g92868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92869 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2321.g92869 ⟨a92868, trivial, trivial, trivial⟩

theorem a92870 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2321.g92870 ⟨trivial, trivial, trivial, trivial⟩

theorem a92871 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92871 ⟨trivial, a92870, trivial⟩

theorem a92872 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2321.g92872 ⟨trivial, a92871, trivial, a92869, trivial⟩

theorem a92873 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2321.g92873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92874 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92874 ⟨trivial, a92873, trivial⟩

theorem a92875 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2321.g92875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92876 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2321.g92876 ⟨a92875, trivial, a92874, trivial, trivial⟩

theorem a92877 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2321.g92877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92878 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2321.g92878 ⟨trivial, a92877, trivial⟩

theorem a92879 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2321.g92879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92880 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2322.g92880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92881 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92881 ⟨trivial, a92880, trivial⟩

theorem a92882 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2322.g92882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92883 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block2322.g92883 ⟨a92882, a92881, a92879, trivial, a92878, trivial, trivial, trivial, a92876, trivial⟩

theorem a92884 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 9 Block2322.g92884 ⟨a92883, trivial, a92872, a92867, trivial, trivial⟩

theorem a92885 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2322.g92885 ⟨trivial, trivial, trivial⟩

theorem a92886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2322.g92886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92887 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2322.g92887 ⟨trivial, trivial, a92886, trivial⟩

theorem a92888 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2322.g92888 ⟨trivial, trivial, trivial, trivial⟩

theorem a92889 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2322.g92889 ⟨trivial, trivial, a92888, trivial⟩

theorem a92890 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2322.g92890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92891 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92891 ⟨trivial, a92890, trivial⟩

theorem a92892 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2322.g92892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92893 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92893 ⟨trivial, a92892, trivial⟩

theorem a92894 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2322.g92894 ⟨trivial, trivial, a92893, trivial⟩

theorem a92895 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2322.g92895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92896 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block2322.g92896 ⟨a92895, trivial, trivial, trivial, trivial, trivial, trivial, a92894, trivial⟩

theorem a92897 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2322.g92897 ⟨a92896, trivial, a92891, trivial, trivial⟩

theorem a92898 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92898 ⟨trivial, a92897, trivial⟩

theorem a92899 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2322.g92899 ⟨trivial, trivial, trivial⟩

theorem a92900 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2322.g92900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92901 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 13 Block2322.g92901 ⟨a92900, trivial, trivial, a92899, trivial, trivial⟩

theorem a92902 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2322.g92902 ⟨trivial, trivial, trivial, trivial⟩

theorem a92903 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2322.g92903 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92904 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92904 ⟨trivial, a92903, trivial⟩

theorem a92905 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2322.g92905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92906 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block2322.g92906 ⟨a92905, a92904, trivial, trivial, a92902, trivial, trivial, trivial, a92901, trivial⟩

theorem a92907 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2322.g92907 ⟨a92906, a92898, a92889, a92887, trivial, trivial⟩

theorem a92908 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92908 ⟨trivial, a92907, trivial⟩

theorem a92909 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2322.g92909 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92910 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92910 ⟨trivial, a92909, trivial⟩

theorem a92911 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2322.g92911 ⟨trivial, a92910, trivial, trivial, trivial, trivial, trivial⟩

theorem a92912 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2322.g92912 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92913 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92913 ⟨trivial, a92912, trivial⟩

theorem a92914 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2322.g92914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92915 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2322.g92915 ⟨a92914, a92913, trivial, trivial, trivial, trivial, trivial⟩

theorem a92916 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2322.g92916 ⟨trivial, a92915, trivial⟩

theorem a92917 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2322.g92917 ⟨trivial, a92916, trivial, trivial, trivial, trivial, trivial, trivial, a92911, trivial⟩

theorem a92918 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2322.g92918 ⟨a92917, a92908, a92885, trivial, trivial, trivial, a92884, trivial⟩

theorem a92919 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2322.g92919 ⟨a92918, a92864, a92750, trivial, trivial⟩

theorem a92920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2323.g92920 ⟨trivial, trivial, trivial, trivial⟩

theorem a92921 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2323.g92921 ⟨trivial, a92920, trivial⟩

theorem a92922 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2323.g92922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92923 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2323.g92923 ⟨a92922, trivial, a92921, trivial, trivial⟩

theorem a92924 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2323.g92924 ⟨trivial, a92923, trivial⟩

theorem a92925 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2323.g92925 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92926 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2323.g92926 ⟨trivial, a92925, trivial⟩

theorem a92927 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2323.g92927 ⟨trivial, a92926, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92928 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2323.g92928 ⟨a92927, a92924, trivial, trivial, trivial⟩

theorem a92929 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2323.g92929 ⟨trivial, a92928, trivial⟩

theorem a92930 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2323.g92930 ⟨a92929, a92919, trivial⟩

theorem a92931 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2323.g92931 ⟨trivial, trivial, trivial, trivial⟩

theorem a92932 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2323.g92932 ⟨trivial, trivial, a92931, trivial⟩

theorem a92933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2323.g92933 ⟨trivial, trivial, trivial, trivial⟩

theorem a92934 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2323.g92934 ⟨trivial, a92933, trivial⟩

theorem a92935 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2323.g92935 ⟨trivial, a92934, a92932, trivial⟩

theorem a92936 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2323.g92936 ⟨trivial, trivial, trivial, trivial⟩

theorem a92937 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2323.g92937 ⟨trivial, trivial, a92936, trivial⟩

theorem a92938 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2323.g92938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92939 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2323.g92939 ⟨a92938, trivial, trivial, trivial⟩

theorem a92940 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2323.g92940 ⟨trivial, a92939, trivial⟩

theorem a92941 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2323.g92941 ⟨trivial, a92940, a92937, a92935, trivial⟩

theorem a92942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2323.g92942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92943 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2323.g92943 ⟨trivial, a92942, trivial⟩

theorem a92944 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2323.g92944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92945 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2323.g92945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92944, trivial⟩

theorem a92946 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2323.g92946 ⟨a92945, a92943, trivial, trivial⟩

theorem a92947 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2323.g92947 ⟨trivial, trivial, a92946, trivial⟩

theorem a92948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2323.g92948 ⟨trivial, trivial, trivial, trivial⟩

theorem a92949 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2323.g92949 ⟨trivial, trivial, trivial, trivial⟩

theorem a92950 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 26 Block2323.g92950 ⟨trivial, trivial, a92949, trivial, a92948, trivial⟩

theorem a92951 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2323.g92951 ⟨trivial, trivial, trivial, trivial⟩

theorem a92952 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2323.g92952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92953 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2323.g92953 ⟨a92952, a92951, a92950, trivial⟩

theorem a92954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2323.g92954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92955 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2323.g92955 ⟨trivial, a92954, trivial⟩

theorem a92956 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2323.g92956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92957 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2323.g92957 ⟨a92956, trivial, a92955, trivial, trivial⟩

theorem a92958 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2323.g92958 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92959 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2323.g92959 ⟨trivial, trivial, a92958, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
