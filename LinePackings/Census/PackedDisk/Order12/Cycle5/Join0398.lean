module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1592
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1593
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1594
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1595
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0397

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a63680 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1592.g63680 ⟨a63679, trivial, a63678, trivial⟩

theorem a63681 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1592.g63681 ⟨trivial, trivial, trivial⟩

theorem a63682 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1592.g63682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63683 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1592.g63683 ⟨a63682, a63681, trivial, trivial, trivial⟩

theorem a63684 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1592.g63684 ⟨a63683, a63680, trivial⟩

theorem a63685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1592.g63685 ⟨trivial, trivial, trivial, trivial⟩

theorem a63686 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1592.g63686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1592.g63687 ⟨a63686, a63685, trivial⟩

theorem a63688 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1592.g63688 ⟨trivial, trivial, trivial, trivial⟩

theorem a63689 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 111 Block1592.g63689 ⟨trivial, trivial, a63688, trivial, trivial, trivial, trivial, trivial⟩

theorem a63690 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1592.g63690 ⟨a63689, trivial, trivial, a63687, trivial⟩

theorem a63691 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1592.g63691 ⟨a63690, a63684, trivial⟩

theorem a63692 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1592.g63692 ⟨trivial, trivial, trivial, trivial⟩

theorem a63693 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1592.g63693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63694 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1592.g63694 ⟨a63693, a63692, trivial⟩

theorem a63695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1592.g63695 ⟨trivial, trivial, trivial⟩

theorem a63696 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1592.g63696 ⟨trivial, a63695, trivial⟩

theorem a63697 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1592.g63697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1592.g63698 ⟨a63697, a63696, a63694, trivial⟩

theorem a63699 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1592.g63699 ⟨trivial, trivial, trivial⟩

theorem a63700 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1592.g63700 ⟨trivial, a63699, trivial⟩

theorem a63701 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1592.g63701 ⟨trivial, a63700, trivial⟩

theorem a63702 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1592.g63702 ⟨trivial, trivial, trivial, trivial⟩

theorem a63703 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1592.g63703 ⟨trivial, trivial, trivial, a63702, trivial⟩

theorem a63704 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1592.g63704 ⟨trivial, trivial, trivial⟩

theorem a63705 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1592.g63705 ⟨trivial, trivial, a63704, trivial⟩

theorem a63706 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1592.g63706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63707 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 110 Block1592.g63707 ⟨a63706, trivial, trivial, a63705, trivial, trivial, trivial, a63703, trivial⟩

theorem a63708 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1592.g63708 ⟨a63707, a63701, trivial, trivial, a63698, trivial⟩

theorem a63709 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1592.g63709 ⟨a63708, a63691, trivial⟩

theorem a63710 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1592.g63710 ⟨trivial, trivial, trivial⟩

theorem a63711 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1592.g63711 ⟨trivial, a63710, trivial⟩

theorem a63712 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1592.g63712 ⟨a63711, a63709, trivial⟩

theorem a63713 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1592.g63713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1592.g63714 ⟨trivial, trivial, a63713, trivial⟩

theorem a63715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1592.g63715 ⟨trivial, trivial, a63714, trivial⟩

theorem a63716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1592.g63716 ⟨trivial, a63715, trivial⟩

theorem a63717 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1592.g63717 ⟨trivial, a63716, trivial⟩

theorem a63718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1592.g63718 ⟨trivial, trivial, trivial, trivial⟩

theorem a63719 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1592.g63719 ⟨trivial, trivial, trivial, trivial, trivial, a63718, trivial⟩

theorem a63720 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1593.g63720 ⟨a63719, a63717, trivial⟩

theorem a63721 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1593.g63721 ⟨trivial, trivial, trivial, trivial⟩

theorem a63722 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1593.g63722 ⟨trivial, trivial, trivial, trivial⟩

theorem a63723 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1593.g63723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1593.g63724 ⟨a63723, a63722, trivial⟩

theorem a63725 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1593.g63725 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63726 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1593.g63726 ⟨a63725, a63724, trivial⟩

theorem a63727 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1593.g63727 ⟨trivial, trivial, trivial⟩

theorem a63728 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63728 ⟨trivial, a63727, trivial⟩

theorem a63729 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63729 ⟨trivial, a63728, trivial⟩

theorem a63730 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1593.g63730 ⟨trivial, trivial, trivial, trivial⟩

theorem a63731 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1593.g63731 ⟨trivial, trivial, trivial, trivial, trivial, a63730, trivial⟩

theorem a63732 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1593.g63732 ⟨a63731, a63729, a63726, trivial⟩

theorem a63733 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63733 ⟨trivial, a63732, trivial⟩

theorem a63734 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1593.g63734 ⟨trivial, trivial, trivial, trivial⟩

theorem a63735 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1593.g63735 ⟨trivial, trivial, trivial, trivial⟩

theorem a63736 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1593.g63736 ⟨trivial, trivial, trivial, a63735, trivial⟩

theorem a63737 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63737 ⟨trivial, a63736, trivial⟩

theorem a63738 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1593.g63738 ⟨trivial, a63737, trivial, trivial, trivial, trivial, trivial, a63734, trivial⟩

theorem a63739 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block1593.g63739 ⟨a63738, a63733, trivial, a63721, trivial, trivial, a63720, trivial⟩

theorem a63740 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1593.g63740 ⟨a63739, a63712, trivial, trivial⟩

theorem a63741 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1593.g63741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63742 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1593.g63742 ⟨a63741, trivial, trivial, trivial, trivial⟩

theorem a63743 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1593.g63743 ⟨a63742, trivial, trivial⟩

theorem a63744 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1593.g63744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1593.g63745 ⟨a63744, trivial, trivial, trivial, trivial⟩

theorem a63746 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1593.g63746 ⟨a63745, a63743, trivial⟩

theorem a63747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1593.g63747 ⟨trivial, trivial, trivial, trivial⟩

theorem a63748 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1593.g63748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63749 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1593.g63749 ⟨a63748, trivial, trivial, trivial, a63747, trivial⟩

theorem a63750 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1593.g63750 ⟨a63749, a63746, trivial⟩

theorem a63751 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63751 ⟨trivial, a63750, trivial⟩

theorem a63752 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1593.g63752 ⟨trivial, trivial, trivial, trivial⟩

theorem a63753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1593.g63753 ⟨trivial, trivial, trivial⟩

theorem a63754 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63754 ⟨trivial, a63753, trivial⟩

theorem a63755 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63755 ⟨trivial, a63754, trivial⟩

theorem a63756 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63756 ⟨trivial, a63755, trivial⟩

theorem a63757 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1593.g63757 ⟨trivial, trivial, trivial⟩

theorem a63758 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63758 ⟨trivial, a63757, trivial⟩

theorem a63759 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1593.g63759 ⟨trivial, a63758, trivial⟩

theorem a63760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1594.g63760 ⟨trivial, trivial, trivial⟩

theorem a63761 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63761 ⟨trivial, a63760, trivial⟩

theorem a63762 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1594.g63762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63763 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1594.g63763 ⟨a63762, trivial, a63761, trivial⟩

theorem a63764 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63764 ⟨trivial, a63763, trivial⟩

theorem a63765 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1594.g63765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63766 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1594.g63766 ⟨a63765, a63764, a63759, a63756, trivial, trivial, a63752, trivial⟩

theorem a63767 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1594.g63767 ⟨a63766, a63751, trivial, trivial⟩

theorem a63768 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63768 ⟨trivial, a63767, trivial⟩

theorem a63769 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1594.g63769 ⟨trivial, trivial, trivial⟩

theorem a63770 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63770 ⟨trivial, a63769, trivial⟩

theorem a63771 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1594.g63771 ⟨trivial, a63770, trivial, trivial, trivial⟩

theorem a63772 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1594.g63772 ⟨trivial, trivial, trivial, trivial⟩

theorem a63773 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63773 ⟨trivial, a63772, trivial⟩

theorem a63774 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63774 ⟨trivial, a63773, trivial⟩

theorem a63775 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1594.g63775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63776 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1594.g63776 ⟨a63775, a63774, trivial⟩

theorem a63777 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63777 ⟨trivial, a63776, trivial⟩

theorem a63778 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1594.g63778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63779 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1594.g63779 ⟨a63778, a63777, a63771, trivial, trivial⟩

theorem a63780 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1594.g63780 ⟨trivial, trivial, trivial⟩

theorem a63781 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1594.g63781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63782 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1594.g63782 ⟨a63781, trivial, a63780, trivial⟩

theorem a63783 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63783 ⟨trivial, a63782, trivial⟩

theorem a63784 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1594.g63784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63785 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1594.g63785 ⟨a63784, a63783, trivial, trivial, trivial⟩

theorem a63786 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63786 ⟨trivial, a63785, trivial⟩

theorem a63787 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1594.g63787 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63788 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1594.g63788 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63789 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63789 ⟨trivial, a63788, trivial⟩

theorem a63790 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1594.g63790 ⟨trivial, a63789, trivial, trivial, trivial, trivial, trivial, a63787, trivial⟩

theorem a63791 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1594.g63791 ⟨a63790, a63786, trivial, trivial, trivial, a63779, trivial⟩

theorem a63792 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1594.g63792 ⟨a63791, a63768, a63740, trivial⟩

theorem a63793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1594.g63793 ⟨trivial, trivial, trivial⟩

theorem a63794 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63794 ⟨trivial, a63793, trivial⟩

theorem a63795 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1594.g63795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63796 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1594.g63796 ⟨a63795, a63794, trivial, trivial⟩

theorem a63797 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1594.g63797 ⟨trivial, trivial, a63796, trivial⟩

theorem a63798 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1594.g63798 ⟨trivial, a63797, trivial⟩

theorem a63799 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1594.g63799 ⟨a63798, a63792, trivial⟩

theorem a63800 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1595.g63800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63801 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1595.g63801 ⟨trivial, trivial, a63800, trivial⟩

theorem a63802 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63802 ⟨trivial, a63801, trivial⟩

theorem a63803 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63803 ⟨trivial, a63802, trivial⟩

theorem a63804 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1595.g63804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1595.g63805 ⟨a63804, a63803, trivial⟩

theorem a63806 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63806 ⟨trivial, a63805, trivial⟩

theorem a63807 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1595.g63807 ⟨trivial, trivial, trivial, trivial⟩

theorem a63808 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63808 ⟨trivial, a63807, trivial⟩

theorem a63809 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63809 ⟨trivial, a63808, trivial⟩

theorem a63810 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63810 ⟨trivial, a63809, trivial⟩

theorem a63811 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1595.g63811 ⟨trivial, trivial, trivial, trivial⟩

theorem a63812 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63812 ⟨trivial, a63811, trivial⟩

theorem a63813 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1595.g63813 ⟨trivial, a63812, trivial, trivial, trivial, trivial, trivial, a63810, trivial⟩

theorem a63814 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1595.g63814 ⟨a63813, a63806, trivial, trivial⟩

theorem a63815 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1595.g63815 ⟨trivial, trivial, trivial⟩

theorem a63816 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63816 ⟨trivial, a63815, trivial⟩

theorem a63817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63817 ⟨trivial, a63816, trivial⟩

theorem a63818 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63818 ⟨trivial, a63817, trivial⟩

theorem a63819 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1595.g63819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63820 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1595.g63820 ⟨a63819, a63818, trivial, trivial⟩

theorem a63821 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63821 ⟨trivial, a63820, trivial⟩

theorem a63822 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1595.g63822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63823 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1595.g63823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a63822, trivial⟩

theorem a63824 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1595.g63824 ⟨a63823, a63821, trivial, a63814, trivial⟩

theorem a63825 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1595.g63825 ⟨trivial, trivial, trivial, trivial⟩

theorem a63826 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1595.g63826 ⟨trivial, trivial, a63825, trivial⟩

theorem a63827 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1595.g63827 ⟨trivial, trivial, trivial⟩

theorem a63828 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63828 ⟨trivial, a63827, trivial⟩

theorem a63829 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1595.g63829 ⟨trivial, a63828, trivial, trivial, trivial⟩

theorem a63830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1595.g63830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63831 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1595.g63831 ⟨trivial, a63830, trivial⟩

theorem a63832 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1595.g63832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63833 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1595.g63833 ⟨a63832, a63831, a63829, trivial⟩

theorem a63834 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1595.g63834 ⟨trivial, trivial, trivial, trivial⟩

theorem a63835 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1595.g63835 ⟨a63834, trivial, a63833, trivial⟩

theorem a63836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1595.g63836 ⟨trivial, trivial, trivial⟩

theorem a63837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1595.g63837 ⟨trivial, trivial, a63836, trivial⟩

theorem a63838 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1595.g63838 ⟨trivial, trivial, trivial, trivial⟩

theorem a63839 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1595.g63839 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
