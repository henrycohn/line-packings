module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2220
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2221
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2222
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2223
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0554

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a88800 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2220.g88800 ⟨a88799, a88796, trivial⟩

theorem a88801 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2220.g88801 ⟨trivial, trivial, trivial, trivial⟩

theorem a88802 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2220.g88802 ⟨trivial, trivial, trivial⟩

theorem a88803 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2220.g88803 ⟨trivial, a88802, trivial, trivial⟩

theorem a88804 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88804 ⟨trivial, a88803, trivial⟩

theorem a88805 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2220.g88805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88806 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2220.g88806 ⟨a88805, a88804, trivial, trivial, a88801, trivial⟩

theorem a88807 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2220.g88807 ⟨a88806, a88800, trivial⟩

theorem a88808 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88808 ⟨trivial, a88807, trivial⟩

theorem a88809 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2220.g88809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2220.g88810 ⟨a88809, trivial, trivial⟩

theorem a88811 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88811 ⟨trivial, a88810, trivial⟩

theorem a88812 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2220.g88812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88813 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2220.g88813 ⟨a88812, a88811, trivial, trivial⟩

theorem a88814 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2220.g88814 ⟨trivial, trivial, trivial, trivial⟩

theorem a88815 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88815 ⟨trivial, a88814, trivial⟩

theorem a88816 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2220.g88816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88817 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2220.g88817 ⟨a88816, a88815, trivial, a88813, trivial⟩

theorem a88818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2220.g88818 ⟨trivial, trivial, trivial, trivial⟩

theorem a88819 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88819 ⟨trivial, a88818, trivial⟩

theorem a88820 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2220.g88820 ⟨trivial, a88819, trivial, trivial⟩

theorem a88821 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2220.g88821 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88822 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2220.g88822 ⟨a88821, a88820, trivial⟩

theorem a88823 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88823 ⟨trivial, a88822, trivial⟩

theorem a88824 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88824 ⟨trivial, a88823, trivial⟩

theorem a88825 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2220.g88825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2220.g88826 ⟨a88825, trivial, trivial⟩

theorem a88827 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88827 ⟨trivial, a88826, trivial⟩

theorem a88828 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2220.g88828 ⟨trivial, a88827, trivial, trivial⟩

theorem a88829 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2220.g88829 ⟨trivial, trivial, trivial, trivial⟩

theorem a88830 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88830 ⟨trivial, a88829, trivial⟩

theorem a88831 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2220.g88831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88832 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2220.g88832 ⟨a88831, a88830, a88828, trivial⟩

theorem a88833 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88833 ⟨trivial, a88832, trivial⟩

theorem a88834 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2220.g88834 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88835 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2220.g88835 ⟨trivial, trivial, trivial, trivial⟩

theorem a88836 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88836 ⟨trivial, a88835, trivial⟩

theorem a88837 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88837 ⟨trivial, a88836, trivial⟩

theorem a88838 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2220.g88838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88839 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2220.g88839 ⟨trivial, a88838, trivial⟩

theorem a88840 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2221.g88840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88841 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2221.g88841 ⟨a88840, a88839, a88837, trivial, trivial, trivial, trivial, a88834, trivial⟩

theorem a88842 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2221.g88842 ⟨a88841, a88833, a88824, trivial, trivial, trivial, a88817, trivial⟩

theorem a88843 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2221.g88843 ⟨a88842, a88808, trivial, trivial, a88792, trivial⟩

theorem a88844 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2221.g88844 ⟨a88843, a88775, trivial⟩

theorem a88845 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2221.g88845 ⟨trivial, trivial, trivial⟩

theorem a88846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2221.g88846 ⟨trivial, a88845, trivial⟩

theorem a88847 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2221.g88847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88848 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2221.g88848 ⟨a88847, a88846, trivial⟩

theorem a88849 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2221.g88849 ⟨trivial, a88848, trivial⟩

theorem a88850 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2221.g88850 ⟨a88849, a88844, trivial⟩

theorem a88851 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2221.g88851 ⟨trivial, trivial, trivial⟩

theorem a88852 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2221.g88852 ⟨trivial, a88851, trivial⟩

theorem a88853 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2221.g88853 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88854 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2221.g88854 ⟨a88853, a88852, trivial⟩

theorem a88855 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2221.g88855 ⟨trivial, trivial, trivial⟩

theorem a88856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2221.g88856 ⟨a88855, trivial⟩

theorem a88857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2221.g88857 ⟨trivial, a88856, trivial⟩

theorem a88858 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2221.g88858 ⟨trivial, a88857, trivial⟩

theorem a88859 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2221.g88859 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88860 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2221.g88860 ⟨a88859, a88858, trivial⟩

theorem a88861 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2221.g88861 ⟨trivial, a88860, trivial⟩

theorem a88862 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2221.g88862 ⟨trivial, a88861, a88854, trivial⟩

theorem a88863 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2221.g88863 ⟨a88862, a88850, a88712, trivial⟩

theorem a88864 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2221.g88864 ⟨trivial, trivial, trivial⟩

theorem a88865 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2221.g88865 ⟨trivial, a88864, trivial⟩

theorem a88866 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2221.g88866 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2221.g88867 ⟨a88866, a88865, trivial, trivial⟩

theorem a88868 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2221.g88868 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88869 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2221.g88869 ⟨trivial, trivial, trivial, trivial, a88868, trivial⟩

theorem a88870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2221.g88870 ⟨a88869, a88867, trivial⟩

theorem a88871 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2221.g88871 ⟨a88870, trivial⟩

theorem a88872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2221.g88872 ⟨trivial, trivial, trivial⟩

theorem a88873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2221.g88873 ⟨a88872, trivial⟩

theorem a88874 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2221.g88874 ⟨a88873, a88871, trivial⟩

theorem a88875 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2221.g88875 ⟨trivial, trivial, trivial, trivial⟩

theorem a88876 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2221.g88876 ⟨trivial, a88875, trivial⟩

theorem a88877 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2221.g88877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88878 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2221.g88878 ⟨a88877, a88876, trivial, trivial⟩

theorem a88879 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2221.g88879 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88880 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2222.g88880 ⟨a88879, a88878, trivial⟩

theorem a88881 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2222.g88881 ⟨a88880, trivial⟩

theorem a88882 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2222.g88882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88883 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2222.g88883 ⟨trivial, trivial, trivial, a88882, trivial⟩

theorem a88884 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2222.g88884 ⟨trivial, a88883, trivial⟩

theorem a88885 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2222.g88885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88886 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2222.g88886 ⟨a88885, a88884, trivial, trivial, trivial⟩

theorem a88887 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2222.g88887 ⟨trivial, a88886, trivial⟩

theorem a88888 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2222.g88888 ⟨a88887, trivial⟩

theorem a88889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2222.g88889 ⟨a88888, a88881, trivial, trivial⟩

theorem a88890 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2222.g88890 ⟨a88889, a88874, trivial⟩

theorem a88891 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2222.g88891 ⟨a88890, trivial⟩

theorem a88892 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2222.g88892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88893 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2222.g88893 ⟨trivial, a88892, trivial⟩

theorem a88894 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2222.g88894 ⟨trivial, a88893, trivial⟩

theorem a88895 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2222.g88895 ⟨trivial, a88894, trivial, trivial, trivial, trivial, trivial⟩

theorem a88896 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2222.g88896 ⟨a88895, trivial, trivial⟩

theorem a88897 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2222.g88897 ⟨trivial, trivial, trivial, trivial⟩

theorem a88898 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2222.g88898 ⟨trivial, trivial, a88897, trivial⟩

theorem a88899 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2222.g88899 ⟨trivial, a88898, trivial⟩

theorem a88900 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2222.g88900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88901 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2222.g88901 ⟨a88900, a88899, trivial, trivial, trivial⟩

theorem a88902 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2222.g88902 ⟨a88901, trivial⟩

theorem a88903 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2222.g88903 ⟨trivial, trivial, trivial, trivial⟩

theorem a88904 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2222.g88904 ⟨trivial, a88903, trivial⟩

theorem a88905 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2222.g88905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88906 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2222.g88906 ⟨a88905, a88904, trivial, trivial⟩

theorem a88907 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2222.g88907 ⟨a88906, trivial⟩

theorem a88908 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2222.g88908 ⟨trivial, a88907, a88902, trivial⟩

theorem a88909 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2222.g88909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88910 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2222.g88910 ⟨a88909, trivial, trivial⟩

theorem a88911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2222.g88911 ⟨trivial, a88910, trivial⟩

theorem a88912 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2222.g88912 ⟨trivial, a88911, trivial⟩

theorem a88913 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2222.g88913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88914 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2222.g88914 ⟨a88913, a88912, trivial, trivial⟩

theorem a88915 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2222.g88915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88916 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2222.g88916 ⟨a88915, trivial, trivial, trivial, trivial⟩

theorem a88917 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2222.g88917 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88918 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2222.g88918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a88917, trivial⟩

theorem a88919 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2222.g88919 ⟨a88918, trivial, a88916, trivial⟩

theorem a88920 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2223.g88920 ⟨trivial, a88919, trivial⟩

theorem a88921 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2223.g88921 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88922 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2223.g88922 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88923 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2223.g88923 ⟨trivial, trivial, trivial, a88922, trivial⟩

theorem a88924 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2223.g88924 ⟨trivial, a88923, trivial⟩

theorem a88925 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2223.g88925 ⟨trivial, a88924, trivial, trivial, trivial, trivial, a88921, trivial⟩

theorem a88926 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2223.g88926 ⟨a88925, a88920, trivial, trivial⟩

theorem a88927 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2223.g88927 ⟨a88926, trivial⟩

theorem a88928 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2223.g88928 ⟨trivial, a88927, a88914, trivial⟩

theorem a88929 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2223.g88929 ⟨trivial, trivial, trivial, trivial⟩

theorem a88930 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2223.g88930 ⟨trivial, a88929, trivial⟩

theorem a88931 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2223.g88931 ⟨trivial, a88930, trivial⟩

theorem a88932 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2223.g88932 ⟨trivial, a88931, trivial, trivial⟩

theorem a88933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2223.g88933 ⟨trivial, trivial, trivial, trivial⟩

theorem a88934 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2223.g88934 ⟨trivial, a88933, trivial⟩

theorem a88935 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2223.g88935 ⟨trivial, a88934, trivial, trivial⟩

theorem a88936 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2223.g88936 ⟨a88935, trivial⟩

theorem a88937 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2223.g88937 ⟨trivial, a88936, trivial, trivial, trivial, a88932, trivial⟩

theorem a88938 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2223.g88938 ⟨a88937, a88928, a88908, trivial, a88896, trivial⟩

theorem a88939 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2223.g88939 ⟨a88938, trivial, trivial⟩

theorem a88940 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2223.g88940 ⟨a88939, a88891, trivial⟩

theorem a88941 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2223.g88941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88942 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2223.g88942 ⟨a88941, trivial, trivial, trivial, trivial, trivial⟩

theorem a88943 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2223.g88943 ⟨a88942, trivial, trivial⟩

theorem a88944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2223.g88944 ⟨trivial, trivial, trivial, trivial⟩

theorem a88945 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2223.g88945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88946 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2223.g88946 ⟨a88945, trivial, trivial⟩

theorem a88947 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2223.g88947 ⟨trivial, a88946, trivial⟩

theorem a88948 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2223.g88948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88949 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2223.g88949 ⟨a88948, a88947, trivial, trivial, a88944, trivial⟩

theorem a88950 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2223.g88950 ⟨a88949, a88943, trivial⟩

theorem a88951 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2223.g88951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88952 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2223.g88952 ⟨a88951, trivial, trivial⟩

theorem a88953 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2223.g88953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2223.g88954 ⟨a88953, trivial, trivial⟩

theorem a88955 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2223.g88955 ⟨trivial, a88954, trivial⟩

theorem a88956 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2223.g88956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88957 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2223.g88957 ⟨a88956, a88955, a88952, trivial⟩

theorem a88958 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2223.g88958 ⟨trivial, trivial, trivial, trivial⟩

theorem a88959 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2223.g88959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
