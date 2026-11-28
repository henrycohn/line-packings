module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2592
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2593
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2594
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2595
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0647

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a103680 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2592.g103680 ⟨a103679, trivial⟩

theorem a103681 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2592.g103681 ⟨trivial, trivial, trivial, trivial⟩

theorem a103682 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2592.g103682 ⟨trivial, trivial, a103681, trivial, trivial, trivial, trivial, trivial⟩

theorem a103683 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2592.g103683 ⟨a103682, a103680, a103676, a103673, trivial⟩

theorem a103684 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2592.g103684 ⟨trivial, trivial, trivial⟩

theorem a103685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2592.g103685 ⟨trivial, a103684, trivial, trivial, trivial⟩

theorem a103686 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2592.g103686 ⟨trivial, a103685, trivial⟩

theorem a103687 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2592.g103687 ⟨a103686, trivial⟩

theorem a103688 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2592.g103688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103689 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2592.g103689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103690 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2592.g103690 ⟨trivial, a103689, trivial⟩

theorem a103691 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2592.g103691 ⟨trivial, a103690, a103688, trivial⟩

theorem a103692 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2592.g103692 ⟨a103691, a103687, a103683, trivial⟩

theorem a103693 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2592.g103693 ⟨trivial, trivial, trivial, trivial⟩

theorem a103694 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2592.g103694 ⟨trivial, trivial, trivial, trivial⟩

theorem a103695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2592.g103695 ⟨trivial, a103694, trivial⟩

theorem a103696 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2592.g103696 ⟨trivial, a103695, trivial⟩

theorem a103697 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2592.g103697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103698 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2592.g103698 ⟨a103697, a103696, a103693, trivial⟩

theorem a103699 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2592.g103699 ⟨trivial, trivial, trivial, trivial⟩

theorem a103700 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2592.g103700 ⟨a103699, trivial, a103698, trivial⟩

theorem a103701 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2592.g103701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103702 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2592.g103702 ⟨a103701, a103700, trivial⟩

theorem a103703 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2592.g103703 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103704 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2592.g103704 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103705 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2592.g103705 ⟨trivial, trivial, a103704, trivial⟩

theorem a103706 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2592.g103706 ⟨trivial, trivial, a103705, trivial, trivial⟩

theorem a103707 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2592.g103707 ⟨trivial, trivial, trivial, trivial⟩

theorem a103708 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2592.g103708 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103709 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2592.g103709 ⟨trivial, trivial, a103708, trivial⟩

theorem a103710 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2592.g103710 ⟨trivial, a103709, trivial⟩

theorem a103711 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2592.g103711 ⟨trivial, a103710, a103707, trivial⟩

theorem a103712 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2592.g103712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103713 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2592.g103713 ⟨a103712, a103711, a103706, a103703, trivial, trivial⟩

theorem a103714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2592.g103714 ⟨a103713, a103702, trivial, trivial⟩

theorem a103715 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2592.g103715 ⟨trivial, trivial, trivial⟩

theorem a103716 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2592.g103716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103717 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2592.g103717 ⟨a103716, a103715, trivial, trivial⟩

theorem a103718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2592.g103718 ⟨trivial, a103717, trivial⟩

theorem a103719 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2592.g103719 ⟨trivial, a103718, trivial⟩

theorem a103720 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2593.g103720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103721 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103721 ⟨trivial, a103720, trivial⟩

theorem a103722 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103722 ⟨trivial, a103721, trivial⟩

theorem a103723 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2593.g103723 ⟨trivial, trivial, a103722, trivial, trivial, trivial, trivial, trivial⟩

theorem a103724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2593.g103724 ⟨a103723, a103719, trivial, trivial⟩

theorem a103725 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2593.g103725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103726 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2593.g103726 ⟨a103725, trivial, trivial, trivial, trivial⟩

theorem a103727 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2593.g103727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103728 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103728 ⟨trivial, a103727, trivial⟩

theorem a103729 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103729 ⟨trivial, a103728, trivial⟩

theorem a103730 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2593.g103730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103731 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2593.g103731 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103732 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103732 ⟨trivial, a103731, trivial⟩

theorem a103733 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2593.g103733 ⟨trivial, a103732, trivial, trivial, trivial, trivial, a103730, trivial⟩

theorem a103734 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2593.g103734 ⟨a103733, a103729, a103726, trivial⟩

theorem a103735 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103735 ⟨trivial, a103734, trivial⟩

theorem a103736 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2593.g103736 ⟨trivial, trivial, trivial, trivial⟩

theorem a103737 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2593.g103737 ⟨a103736, a103735, trivial⟩

theorem a103738 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2593.g103738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103739 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2593.g103739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103740 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103740 ⟨trivial, a103739, trivial⟩

theorem a103741 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103741 ⟨trivial, a103740, trivial⟩

theorem a103742 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2593.g103742 ⟨trivial, trivial, trivial, trivial⟩

theorem a103743 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103743 ⟨trivial, a103742, trivial⟩

theorem a103744 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2593.g103744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103745 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2593.g103745 ⟨a103744, a103743, a103741, trivial, trivial, trivial, a103738, trivial⟩

theorem a103746 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2593.g103746 ⟨a103745, a103737, trivial, trivial⟩

theorem a103747 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103747 ⟨trivial, a103746, trivial⟩

theorem a103748 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2593.g103748 ⟨trivial, trivial, trivial, trivial⟩

theorem a103749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2593.g103749 ⟨a103748, a103747, a103724, trivial⟩

theorem a103750 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2593.g103750 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103751 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2593.g103751 ⟨trivial, trivial, a103750, trivial⟩

theorem a103752 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2593.g103752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103753 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2593.g103753 ⟨a103752, a103751, trivial, trivial⟩

theorem a103754 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2593.g103754 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103755 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2593.g103755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103756 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2593.g103756 ⟨trivial, trivial, trivial, trivial⟩

theorem a103757 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2593.g103757 ⟨trivial, trivial, trivial, trivial⟩

theorem a103758 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2593.g103758 ⟨trivial, a103757, trivial⟩

theorem a103759 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2593.g103759 ⟨trivial, a103758, a103756, trivial, trivial⟩

theorem a103760 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103760 ⟨trivial, a103759, trivial⟩

theorem a103761 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2594.g103761 ⟨trivial, a103760, a103755, trivial⟩

theorem a103762 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2594.g103762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103763 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2594.g103763 ⟨trivial, trivial, a103762, trivial⟩

theorem a103764 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2594.g103764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103765 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2594.g103765 ⟨a103764, a103763, trivial, trivial⟩

theorem a103766 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103766 ⟨trivial, a103765, trivial⟩

theorem a103767 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2594.g103767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103768 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2594.g103768 ⟨a103767, a103766, a103761, a103754, trivial, trivial, a103753, trivial⟩

theorem a103769 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2594.g103769 ⟨a103768, a103749, a103714, trivial⟩

theorem a103770 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2594.g103770 ⟨trivial, trivial, trivial, trivial⟩

theorem a103771 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103771 ⟨trivial, a103770, trivial⟩

theorem a103772 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2594.g103772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103773 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2594.g103773 ⟨a103772, a103771, trivial, trivial⟩

theorem a103774 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2594.g103774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103775 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2594.g103775 ⟨a103774, a103773, trivial⟩

theorem a103776 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2594.g103776 ⟨trivial, trivial, a103775, trivial⟩

theorem a103777 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2594.g103777 ⟨trivial, trivial, trivial⟩

theorem a103778 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103778 ⟨trivial, a103777, trivial⟩

theorem a103779 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2594.g103779 ⟨trivial, a103778, a103776, trivial, trivial⟩

theorem a103780 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2594.g103780 ⟨trivial, trivial, trivial, trivial⟩

theorem a103781 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2594.g103781 ⟨trivial, trivial, trivial, trivial⟩

theorem a103782 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103782 ⟨trivial, a103781, trivial⟩

theorem a103783 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103783 ⟨trivial, a103782, trivial⟩

theorem a103784 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2594.g103784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103785 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2594.g103785 ⟨a103784, a103783, trivial, trivial⟩

theorem a103786 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103786 ⟨trivial, a103785, trivial⟩

theorem a103787 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2594.g103787 ⟨trivial, a103786, a103780, trivial⟩

theorem a103788 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2594.g103788 ⟨trivial, trivial, trivial, trivial⟩

theorem a103789 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2594.g103789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103790 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103790 ⟨trivial, a103789, trivial⟩

theorem a103791 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2594.g103791 ⟨trivial, a103790, trivial, trivial⟩

theorem a103792 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2594.g103792 ⟨trivial, trivial, trivial, trivial⟩

theorem a103793 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2594.g103793 ⟨a103792, trivial⟩

theorem a103794 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2594.g103794 ⟨trivial, a103793, a103791, trivial, trivial, trivial, a103788, trivial⟩

theorem a103795 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2594.g103795 ⟨a103794, a103787, trivial, trivial⟩

theorem a103796 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2594.g103796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103797 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2594.g103797 ⟨a103796, trivial, trivial, trivial⟩

theorem a103798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2594.g103798 ⟨a103797, trivial⟩

theorem a103799 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2594.g103799 ⟨trivial, a103798, trivial⟩

theorem a103800 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2595.g103800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103801 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2595.g103801 ⟨a103800, a103799, trivial, trivial⟩

theorem a103802 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2595.g103802 ⟨a103801, trivial⟩

theorem a103803 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2595.g103803 ⟨trivial, trivial, trivial, trivial⟩

theorem a103804 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2595.g103804 ⟨trivial, a103803, trivial⟩

theorem a103805 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2595.g103805 ⟨trivial, a103804, trivial, trivial, trivial⟩

theorem a103806 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2595.g103806 ⟨trivial, trivial, trivial, trivial⟩

theorem a103807 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2595.g103807 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103808 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2595.g103808 ⟨a103807, trivial⟩

theorem a103809 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2595.g103809 ⟨trivial, a103808, a103806, trivial, trivial, a103805, trivial⟩

theorem a103810 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2595.g103810 ⟨a103809, a103802, a103795, trivial⟩

theorem a103811 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2595.g103811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103812 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2595.g103812 ⟨a103811, trivial, trivial, trivial⟩

theorem a103813 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2595.g103813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103814 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2595.g103814 ⟨a103813, trivial, trivial, trivial, trivial⟩

theorem a103815 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2595.g103815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103816 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2595.g103816 ⟨trivial, a103815, trivial⟩

theorem a103817 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2595.g103817 ⟨trivial, a103816, trivial⟩

theorem a103818 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2595.g103818 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103819 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2595.g103819 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103820 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2595.g103820 ⟨trivial, a103819, trivial⟩

theorem a103821 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2595.g103821 ⟨trivial, a103820, trivial, trivial, trivial, trivial, a103818, trivial⟩

theorem a103822 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2595.g103822 ⟨a103821, a103817, a103814, trivial⟩

theorem a103823 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2595.g103823 ⟨trivial, a103822, trivial⟩

theorem a103824 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2595.g103824 ⟨trivial, trivial, trivial, trivial⟩

theorem a103825 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2595.g103825 ⟨a103824, a103823, a103812, trivial⟩

theorem a103826 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2595.g103826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103827 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2595.g103827 ⟨trivial, trivial, trivial, trivial⟩

theorem a103828 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2595.g103828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103829 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2595.g103829 ⟨a103828, a103827, a103826, trivial⟩

theorem a103830 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2595.g103830 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103831 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2595.g103831 ⟨trivial, a103830, trivial⟩

theorem a103832 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2595.g103832 ⟨trivial, a103831, trivial, trivial, trivial⟩

theorem a103833 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2595.g103833 ⟨trivial, a103832, trivial⟩

theorem a103834 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2595.g103834 ⟨trivial, a103833, trivial, trivial⟩

theorem a103835 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2595.g103835 ⟨trivial, trivial, trivial, trivial⟩

theorem a103836 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2595.g103836 ⟨trivial, a103835, trivial⟩

theorem a103837 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2595.g103837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103838 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2595.g103838 ⟨a103837, a103836, a103834, trivial, trivial, trivial, a103829, trivial⟩

theorem a103839 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2595.g103839 ⟨a103838, a103825, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
