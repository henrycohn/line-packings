module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0892
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0893
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0894
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0895
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0222

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a35680 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0892.g35680 ⟨a35679, trivial⟩

theorem a35681 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0892.g35681 ⟨trivial, a35680, trivial, trivial⟩

theorem a35682 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0892.g35682 ⟨trivial, trivial, trivial, trivial⟩

theorem a35683 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35683 ⟨trivial, a35682, trivial⟩

theorem a35684 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0892.g35684 ⟨trivial, a35683, trivial, trivial, trivial⟩

theorem a35685 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35685 ⟨trivial, a35684, trivial⟩

theorem a35686 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 175 Block0892.g35686 ⟨trivial, a35685, trivial, a35681, trivial, trivial, trivial, trivial, trivial⟩

theorem a35687 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0892.g35687 ⟨a35686, a35678, trivial, trivial, trivial, a35672, trivial⟩

theorem a35688 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0892.g35688 ⟨a35687, a35665, trivial, trivial, a35659, trivial⟩

theorem a35689 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0892.g35689 ⟨a35688, a35650, trivial⟩

theorem a35690 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0892.g35690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35691 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0892.g35691 ⟨a35690, trivial, trivial, trivial⟩

theorem a35692 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0892.g35692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35693 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0892.g35693 ⟨a35692, a35691, trivial⟩

theorem a35694 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0892.g35694 ⟨trivial, trivial, trivial, trivial⟩

theorem a35695 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0892.g35695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35696 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0892.g35696 ⟨a35695, trivial, trivial, trivial⟩

theorem a35697 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35697 ⟨trivial, a35696, trivial⟩

theorem a35698 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35698 ⟨trivial, a35697, trivial⟩

theorem a35699 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0892.g35699 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35700 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35700 ⟨trivial, a35699, trivial⟩

theorem a35701 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35701 ⟨trivial, a35700, trivial⟩

theorem a35702 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0892.g35702 ⟨trivial, a35701, trivial, trivial, trivial⟩

theorem a35703 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0892.g35703 ⟨trivial, trivial, a35702, trivial⟩

theorem a35704 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35704 ⟨trivial, a35703, trivial⟩

theorem a35705 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0892.g35705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35706 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 63 Block0892.g35706 ⟨a35705, a35704, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35707 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0892.g35707 ⟨a35706, a35698, trivial, trivial, trivial, trivial, a35694, trivial⟩

theorem a35708 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0892.g35708 ⟨a35707, trivial, trivial, a35693, trivial⟩

theorem a35709 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0892.g35709 ⟨a35708, trivial, trivial⟩

theorem a35710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0892.g35710 ⟨trivial, trivial, trivial⟩

theorem a35711 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35711 ⟨trivial, a35710, trivial⟩

theorem a35712 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0892.g35712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0892.g35713 ⟨a35712, a35711, trivial, trivial⟩

theorem a35714 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0892.g35714 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35715 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0892.g35715 ⟨a35714, trivial, trivial⟩

theorem a35716 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35716 ⟨trivial, a35715, trivial⟩

theorem a35717 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0892.g35717 ⟨trivial, trivial, trivial⟩

theorem a35718 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0892.g35718 ⟨trivial, a35717, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35719 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0892.g35719 ⟨a35718, a35716, trivial, trivial, a35713, trivial⟩

theorem a35720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0893.g35720 ⟨a35719, a35709, trivial⟩

theorem a35721 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0893.g35721 ⟨trivial, trivial, trivial⟩

theorem a35722 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35722 ⟨trivial, a35721, trivial⟩

theorem a35723 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35723 ⟨trivial, a35722, trivial⟩

theorem a35724 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0893.g35724 ⟨a35723, a35720, trivial⟩

theorem a35725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0893.g35725 ⟨trivial, trivial, trivial⟩

theorem a35726 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0893.g35726 ⟨trivial, trivial, trivial⟩

theorem a35727 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35727 ⟨trivial, a35726, trivial⟩

theorem a35728 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0893.g35728 ⟨trivial, a35727, trivial, trivial, trivial, trivial⟩

theorem a35729 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0893.g35729 ⟨a35728, trivial, trivial, trivial⟩

theorem a35730 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35730 ⟨trivial, a35729, trivial⟩

theorem a35731 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0893.g35731 ⟨trivial, trivial, a35730, trivial⟩

theorem a35732 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0893.g35732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35733 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0893.g35733 ⟨a35732, a35731, trivial⟩

theorem a35734 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35734 ⟨trivial, a35733, trivial⟩

theorem a35735 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0893.g35735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35736 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0893.g35736 ⟨a35735, a35734, trivial, trivial, a35725, trivial⟩

theorem a35737 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0893.g35737 ⟨a35736, trivial, trivial⟩

theorem a35738 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0893.g35738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35739 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0893.g35739 ⟨a35738, trivial, trivial, trivial⟩

theorem a35740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35740 ⟨trivial, a35739, trivial⟩

theorem a35741 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0893.g35741 ⟨trivial, trivial, a35740, trivial⟩

theorem a35742 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35742 ⟨trivial, a35741, trivial⟩

theorem a35743 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35743 ⟨trivial, a35742, trivial⟩

theorem a35744 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0893.g35744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35745 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0893.g35745 ⟨a35744, a35743, trivial, trivial, trivial⟩

theorem a35746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0893.g35746 ⟨a35745, trivial, trivial⟩

theorem a35747 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35747 ⟨trivial, a35746, trivial⟩

theorem a35748 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0893.g35748 ⟨trivial, trivial, trivial, trivial⟩

theorem a35749 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0893.g35749 ⟨trivial, trivial, trivial, trivial⟩

theorem a35750 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35750 ⟨trivial, a35749, trivial⟩

theorem a35751 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0893.g35751 ⟨trivial, a35750, trivial, trivial, trivial, trivial, a35748, trivial⟩

theorem a35752 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0893.g35752 ⟨a35751, a35747, a35737, trivial⟩

theorem a35753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0893.g35753 ⟨trivial, trivial, trivial⟩

theorem a35754 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0893.g35754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35755 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0893.g35755 ⟨a35754, trivial, trivial, trivial⟩

theorem a35756 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0893.g35756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35757 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0893.g35757 ⟨a35756, a35755, trivial⟩

theorem a35758 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35758 ⟨trivial, a35757, trivial⟩

theorem a35759 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0893.g35759 ⟨trivial, trivial, trivial, trivial⟩

theorem a35760 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35760 ⟨trivial, a35759, trivial⟩

theorem a35761 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0894.g35761 ⟨trivial, a35760, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35762 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0894.g35762 ⟨a35761, a35758, trivial, trivial, a35753, trivial⟩

theorem a35763 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0894.g35763 ⟨a35762, trivial, trivial⟩

theorem a35764 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0894.g35764 ⟨trivial, trivial, trivial⟩

theorem a35765 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35765 ⟨trivial, a35764, trivial⟩

theorem a35766 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0894.g35766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35767 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0894.g35767 ⟨a35766, a35765, trivial, trivial, trivial⟩

theorem a35768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0894.g35768 ⟨a35767, trivial, trivial⟩

theorem a35769 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35769 ⟨trivial, a35768, trivial⟩

theorem a35770 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0894.g35770 ⟨trivial, trivial, trivial, trivial⟩

theorem a35771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0894.g35771 ⟨trivial, trivial, trivial⟩

theorem a35772 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35772 ⟨trivial, a35771, trivial⟩

theorem a35773 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0894.g35773 ⟨trivial, a35772, trivial, trivial⟩

theorem a35774 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35774 ⟨trivial, a35773, trivial⟩

theorem a35775 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0894.g35775 ⟨trivial, a35774, trivial, trivial, trivial, a35770, trivial⟩

theorem a35776 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0894.g35776 ⟨a35775, a35769, a35763, trivial⟩

theorem a35777 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35777 ⟨trivial, a35776, trivial⟩

theorem a35778 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0894.g35778 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35779 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0894.g35779 ⟨a35778, trivial, trivial, trivial⟩

theorem a35780 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35780 ⟨trivial, a35779, trivial⟩

theorem a35781 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0894.g35781 ⟨trivial, trivial, a35780, trivial⟩

theorem a35782 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0894.g35782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35783 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0894.g35783 ⟨a35782, a35781, trivial⟩

theorem a35784 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35784 ⟨trivial, a35783, trivial⟩

theorem a35785 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0894.g35785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35786 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0894.g35786 ⟨a35785, a35784, trivial, trivial⟩

theorem a35787 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0894.g35787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35788 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0894.g35788 ⟨a35787, trivial, trivial, trivial⟩

theorem a35789 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35789 ⟨trivial, a35788, trivial⟩

theorem a35790 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0894.g35790 ⟨trivial, trivial, a35789, trivial⟩

theorem a35791 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35791 ⟨trivial, a35790, trivial⟩

theorem a35792 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35792 ⟨trivial, a35791, trivial⟩

theorem a35793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0894.g35793 ⟨trivial, a35792, trivial, trivial⟩

theorem a35794 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35794 ⟨trivial, a35793, trivial⟩

theorem a35795 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0894.g35795 ⟨trivial, a35794, trivial, a35786, trivial⟩

theorem a35796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0894.g35796 ⟨trivial, trivial, trivial⟩

theorem a35797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35797 ⟨trivial, a35796, trivial⟩

theorem a35798 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0894.g35798 ⟨trivial, a35797, trivial, trivial⟩

theorem a35799 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35799 ⟨trivial, a35798, trivial⟩

theorem a35800 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35800 ⟨trivial, a35799, trivial⟩

theorem a35801 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0895.g35801 ⟨trivial, a35800, trivial, trivial⟩

theorem a35802 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0895.g35802 ⟨trivial, trivial, trivial⟩

theorem a35803 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0895.g35803 ⟨trivial, trivial, a35802, trivial⟩

theorem a35804 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0895.g35804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0895.g35805 ⟨a35804, a35803, trivial⟩

theorem a35806 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35806 ⟨trivial, a35805, trivial⟩

theorem a35807 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0895.g35807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35808 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0895.g35808 ⟨a35807, a35806, trivial, trivial⟩

theorem a35809 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0895.g35809 ⟨trivial, trivial, trivial, trivial⟩

theorem a35810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35810 ⟨trivial, a35809, trivial⟩

theorem a35811 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35811 ⟨trivial, a35810, trivial⟩

theorem a35812 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0895.g35812 ⟨trivial, a35811, trivial, trivial⟩

theorem a35813 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35813 ⟨trivial, a35812, trivial⟩

theorem a35814 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0895.g35814 ⟨trivial, a35813, trivial, a35808, trivial⟩

theorem a35815 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35815 ⟨trivial, a35814, trivial⟩

theorem a35816 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0895.g35816 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35817 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0895.g35817 ⟨trivial, trivial, trivial, trivial⟩

theorem a35818 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0895.g35818 ⟨trivial, trivial, trivial, trivial⟩

theorem a35819 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35819 ⟨trivial, a35818, trivial⟩

theorem a35820 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0895.g35820 ⟨trivial, a35819, trivial, trivial⟩

theorem a35821 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0895.g35821 ⟨trivial, trivial, trivial, trivial⟩

theorem a35822 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35822 ⟨trivial, a35821, trivial⟩

theorem a35823 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35823 ⟨trivial, a35822, trivial⟩

theorem a35824 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0895.g35824 ⟨trivial, a35823, trivial, trivial, trivial⟩

theorem a35825 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0895.g35825 ⟨trivial, trivial, trivial⟩

theorem a35826 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35826 ⟨trivial, a35825, trivial⟩

theorem a35827 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0895.g35827 ⟨trivial, a35826, trivial, trivial, trivial⟩

theorem a35828 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35828 ⟨trivial, a35827, trivial⟩

theorem a35829 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0895.g35829 ⟨trivial, a35828, trivial, trivial, a35824, trivial⟩

theorem a35830 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35830 ⟨trivial, a35829, trivial⟩

theorem a35831 : GoodAt (mkPar 12 5) tab12 [9, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0895.g35831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35832 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 174 Block0895.g35832 ⟨a35831, a35830, trivial, a35820, trivial, a35817, trivial, trivial, trivial, a35816, trivial⟩

theorem a35833 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0895.g35833 ⟨a35832, a35815, trivial, a35801, trivial, trivial, trivial, a35795, trivial⟩

theorem a35834 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0895.g35834 ⟨a35833, a35777, trivial, trivial, trivial, a35752, trivial⟩

theorem a35835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0895.g35835 ⟨a35834, a35724, a35689, trivial⟩

theorem a35836 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0895.g35836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35837 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35837 ⟨trivial, a35836, trivial⟩

theorem a35838 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35838 ⟨trivial, a35837, trivial⟩

theorem a35839 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0895.g35839 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
