module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0892
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0893
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0894
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0895
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0222

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a35680 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0892.g35680 ⟨trivial, trivial, trivial, a35679, trivial⟩

theorem a35681 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35681 ⟨trivial, a35680, trivial⟩

theorem a35682 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0892.g35682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35683 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0892.g35683 ⟨a35682, a35681, a35677, trivial, a35676, trivial⟩

theorem a35684 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35684 ⟨trivial, a35683, trivial⟩

theorem a35685 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0892.g35685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35686 : GoodAt (mkPar 11 4) tab11 [7, 6, 4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0892.g35686 ⟨a35685, trivial⟩

theorem a35687 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 127 Block0892.g35687 ⟨a35686, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35688 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 7 Block0892.g35688 ⟨a35687, a35684, a35674, a35670, trivial, trivial, trivial, trivial⟩

theorem a35689 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0892.g35689 ⟨a35688, a35665, a35658, a35651, a35650, trivial⟩

theorem a35690 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0892.g35690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35691 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0892.g35691 ⟨trivial, trivial, trivial, a35690, trivial, trivial⟩

theorem a35692 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0892.g35692 ⟨trivial, trivial, trivial, trivial⟩

theorem a35693 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0892.g35693 ⟨trivial, trivial, trivial⟩

theorem a35694 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35694 ⟨trivial, a35693, trivial⟩

theorem a35695 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0892.g35695 ⟨trivial, a35694, trivial, trivial, trivial⟩

theorem a35696 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0892.g35696 ⟨trivial, trivial, a35695, trivial⟩

theorem a35697 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0892.g35697 ⟨trivial, trivial, trivial⟩

theorem a35698 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0892.g35698 ⟨trivial, trivial, trivial, a35697, trivial⟩

theorem a35699 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35699 ⟨trivial, a35698, trivial⟩

theorem a35700 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0892.g35700 ⟨trivial, a35699, a35696, a35692, trivial⟩

theorem a35701 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0892.g35701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35702 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0892.g35702 ⟨a35701, trivial, trivial⟩

theorem a35703 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0892.g35703 ⟨trivial, trivial, trivial, trivial⟩

theorem a35704 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35704 ⟨trivial, a35703, trivial⟩

theorem a35705 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35705 ⟨trivial, a35704, trivial⟩

theorem a35706 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35706 ⟨trivial, a35705, trivial⟩

theorem a35707 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0892.g35707 ⟨trivial, trivial, trivial, trivial⟩

theorem a35708 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 27 Block0892.g35708 ⟨trivial, trivial, a35707, trivial, trivial, trivial⟩

theorem a35709 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0892.g35709 ⟨a35708, a35706, a35702, trivial⟩

theorem a35710 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0892.g35710 ⟨trivial, trivial, trivial⟩

theorem a35711 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0892.g35711 ⟨trivial, trivial, trivial, trivial⟩

theorem a35712 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0892.g35712 ⟨trivial, trivial, a35711, trivial⟩

theorem a35713 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0892.g35713 ⟨trivial, a35712, trivial⟩

theorem a35714 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0892.g35714 ⟨trivial, a35713, a35710, trivial⟩

theorem a35715 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0892.g35715 ⟨trivial, trivial, trivial, trivial⟩

theorem a35716 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0892.g35716 ⟨trivial, trivial, trivial⟩

theorem a35717 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0892.g35717 ⟨trivial, a35716, trivial, trivial⟩

theorem a35718 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0892.g35718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35719 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0892.g35719 ⟨a35718, trivial⟩

theorem a35720 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 78 Block0893.g35720 ⟨trivial, a35719, a35717, trivial, trivial, trivial, a35715, trivial⟩

theorem a35721 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0893.g35721 ⟨a35720, a35714, trivial, a35709, trivial⟩

theorem a35722 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0893.g35722 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35723 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35723 ⟨trivial, a35722, trivial⟩

theorem a35724 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0893.g35724 ⟨a35723, trivial⟩

theorem a35725 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0893.g35725 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35726 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0893.g35726 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35727 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35727 ⟨trivial, a35726, trivial⟩

theorem a35728 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0893.g35728 ⟨trivial, a35727, a35725, trivial⟩

theorem a35729 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0893.g35729 ⟨a35728, a35724, a35721, trivial⟩

theorem a35730 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0893.g35730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35731 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0893.g35731 ⟨trivial, trivial, a35730, trivial⟩

theorem a35732 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0893.g35732 ⟨trivial, trivial, trivial⟩

theorem a35733 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0893.g35733 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35734 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0893.g35734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35735 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0893.g35735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35736 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35736 ⟨trivial, a35735, trivial⟩

theorem a35737 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35737 ⟨trivial, a35736, trivial⟩

theorem a35738 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0893.g35738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35739 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0893.g35739 ⟨a35738, a35737, a35734, a35733, trivial, trivial⟩

theorem a35740 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0893.g35740 ⟨a35739, a35732, a35731, trivial⟩

theorem a35741 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0893.g35741 ⟨trivial, trivial, trivial⟩

theorem a35742 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0893.g35742 ⟨trivial, trivial, a35741, trivial⟩

theorem a35743 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0893.g35743 ⟨trivial, trivial, trivial⟩

theorem a35744 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35744 ⟨trivial, a35743, trivial⟩

theorem a35745 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0893.g35745 ⟨trivial, a35744, a35742, trivial⟩

theorem a35746 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0893.g35746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35747 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0893.g35747 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35748 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35748 ⟨trivial, a35747, trivial⟩

theorem a35749 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35749 ⟨trivial, a35748, trivial⟩

theorem a35750 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0893.g35750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35751 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0893.g35751 ⟨a35750, a35749, trivial, a35746, trivial⟩

theorem a35752 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0893.g35752 ⟨trivial, trivial, trivial⟩

theorem a35753 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0893.g35753 ⟨trivial, a35752, trivial, trivial⟩

theorem a35754 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0893.g35754 ⟨trivial, a35753, trivial, trivial, trivial, trivial, trivial⟩

theorem a35755 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0893.g35755 ⟨a35754, trivial, a35751, trivial⟩

theorem a35756 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0893.g35756 ⟨trivial, a35755, trivial⟩

theorem a35757 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0893.g35757 ⟨trivial, trivial, trivial, trivial⟩

theorem a35758 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0893.g35758 ⟨a35757, a35756, trivial⟩

theorem a35759 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0893.g35759 ⟨trivial, trivial, trivial, trivial⟩

theorem a35760 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0894.g35760 ⟨trivial, trivial, a35759, trivial, trivial⟩

theorem a35761 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0894.g35761 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35762 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0894.g35762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35763 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35763 ⟨trivial, a35762, trivial⟩

theorem a35764 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0894.g35764 ⟨trivial, a35763, trivial, trivial, a35761, trivial⟩

theorem a35765 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35765 ⟨trivial, a35764, trivial⟩

theorem a35766 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0894.g35766 ⟨trivial, a35765, trivial, trivial⟩

theorem a35767 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0894.g35767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35768 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0894.g35768 ⟨trivial, trivial, trivial, a35767, trivial⟩

theorem a35769 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35769 ⟨trivial, a35768, trivial⟩

theorem a35770 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0894.g35770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35771 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0894.g35771 ⟨a35770, a35769, a35766, a35760, trivial, trivial, trivial⟩

theorem a35772 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0894.g35772 ⟨a35771, a35758, a35745, a35740, trivial⟩

theorem a35773 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0894.g35773 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35774 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0894.g35774 ⟨trivial, trivial, trivial, trivial⟩

theorem a35775 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35775 ⟨trivial, a35774, trivial⟩

theorem a35776 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0894.g35776 ⟨trivial, trivial, trivial, trivial⟩

theorem a35777 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0894.g35777 ⟨trivial, trivial, a35776, trivial⟩

theorem a35778 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0894.g35778 ⟨trivial, trivial, a35777, trivial⟩

theorem a35779 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0894.g35779 ⟨trivial, trivial, trivial, trivial⟩

theorem a35780 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0894.g35780 ⟨trivial, trivial, a35779, trivial⟩

theorem a35781 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35781 ⟨trivial, a35780, trivial⟩

theorem a35782 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0894.g35782 ⟨trivial, a35781, a35778, a35775, trivial⟩

theorem a35783 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0894.g35783 ⟨trivial, trivial, trivial, trivial⟩

theorem a35784 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0894.g35784 ⟨trivial, a35783, trivial, trivial, trivial, trivial⟩

theorem a35785 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0894.g35785 ⟨a35784, trivial, trivial, trivial⟩

theorem a35786 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0894.g35786 ⟨trivial, trivial, trivial⟩

theorem a35787 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35787 ⟨trivial, a35786, trivial⟩

theorem a35788 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0894.g35788 ⟨trivial, a35787, trivial, trivial⟩

theorem a35789 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0894.g35789 ⟨trivial, trivial, trivial, trivial⟩

theorem a35790 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 55 Block0894.g35790 ⟨trivial, trivial, a35789, trivial, trivial, trivial, trivial⟩

theorem a35791 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0894.g35791 ⟨a35790, a35788, a35785, trivial⟩

theorem a35792 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0894.g35792 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35793 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0894.g35793 ⟨a35792, trivial, trivial⟩

theorem a35794 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0894.g35794 ⟨trivial, trivial, trivial, trivial⟩

theorem a35795 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0894.g35795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35796 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0894.g35796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35797 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0894.g35797 ⟨a35796, trivial, a35795, trivial⟩

theorem a35798 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35798 ⟨trivial, a35797, trivial⟩

theorem a35799 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0894.g35799 ⟨trivial, a35798, trivial⟩

theorem a35800 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0895.g35800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35801 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35801 ⟨trivial, a35800, trivial⟩

theorem a35802 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0895.g35802 ⟨trivial, a35801, trivial, trivial⟩

theorem a35803 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0895.g35803 ⟨trivial, trivial, trivial⟩

theorem a35804 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0895.g35804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35805 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0895.g35805 ⟨a35804, a35803, a35802, trivial, trivial, trivial, trivial⟩

theorem a35806 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0895.g35806 ⟨a35805, a35799, a35794, a35793, trivial⟩

theorem a35807 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0895.g35807 ⟨trivial, trivial, trivial, trivial⟩

theorem a35808 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35808 ⟨trivial, a35807, trivial⟩

theorem a35809 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0895.g35809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35810 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0895.g35810 ⟨a35809, a35808, trivial, trivial⟩

theorem a35811 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35811 ⟨trivial, a35810, trivial⟩

theorem a35812 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0895.g35812 ⟨trivial, a35811, trivial, trivial⟩

theorem a35813 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0895.g35813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35814 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0895.g35814 ⟨a35813, trivial, trivial, trivial⟩

theorem a35815 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0895.g35815 ⟨trivial, trivial, trivial, trivial⟩

theorem a35816 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0895.g35816 ⟨trivial, a35815, trivial, trivial, trivial, trivial, trivial⟩

theorem a35817 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0895.g35817 ⟨a35816, trivial, a35814, trivial⟩

theorem a35818 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35818 ⟨trivial, a35817, trivial⟩

theorem a35819 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0895.g35819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35820 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0895.g35820 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35821 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35821 ⟨trivial, a35820, trivial⟩

theorem a35822 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0895.g35822 ⟨trivial, a35821, trivial, trivial⟩

theorem a35823 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0895.g35823 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35824 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35824 ⟨trivial, a35823, trivial⟩

theorem a35825 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0895.g35825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35826 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0895.g35826 ⟨a35825, a35824, a35822, trivial, trivial, a35819, trivial⟩

theorem a35827 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0895.g35827 ⟨a35826, a35818, a35812, a35806, trivial⟩

theorem a35828 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0895.g35828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35829 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35829 ⟨trivial, a35828, trivial⟩

theorem a35830 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0895.g35830 ⟨a35829, a35827, trivial⟩

theorem a35831 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0895.g35831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35832 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0895.g35832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35833 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0895.g35833 ⟨trivial, a35832, trivial⟩

theorem a35834 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0895.g35834 ⟨trivial, a35833, a35831, trivial⟩

theorem a35835 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0895.g35835 ⟨a35834, a35830, a35791, trivial⟩

theorem a35836 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0895.g35836 ⟨trivial, trivial, trivial, trivial⟩

theorem a35837 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0895.g35837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35838 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0895.g35838 ⟨a35837, a35836, trivial, trivial, trivial⟩

theorem a35839 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0895.g35839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
