module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1692
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1693
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1694
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1695
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0422

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a67680 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67680 ⟨trivial, a67679, trivial⟩

theorem a67681 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67681 ⟨trivial, a67680, trivial⟩

theorem a67682 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1692.g67682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67683 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1692.g67683 ⟨a67682, a67681, trivial, trivial⟩

theorem a67684 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1692.g67684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67685 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1692.g67685 ⟨a67684, trivial, trivial, trivial⟩

theorem a67686 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67686 ⟨trivial, a67685, trivial⟩

theorem a67687 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1692.g67687 ⟨trivial, a67686, trivial, a67683, trivial⟩

theorem a67688 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1692.g67688 ⟨trivial, trivial, trivial⟩

theorem a67689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67689 ⟨trivial, a67688, trivial⟩

theorem a67690 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67690 ⟨trivial, a67689, trivial⟩

theorem a67691 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1692.g67691 ⟨trivial, a67690, trivial, trivial, trivial⟩

theorem a67692 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1692.g67692 ⟨trivial, trivial, trivial⟩

theorem a67693 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67693 ⟨trivial, a67692, trivial⟩

theorem a67694 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1692.g67694 ⟨trivial, a67693, trivial, trivial, trivial⟩

theorem a67695 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67695 ⟨trivial, a67694, trivial⟩

theorem a67696 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1692.g67696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67697 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1692.g67697 ⟨a67696, a67695, a67691, trivial⟩

theorem a67698 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67698 ⟨trivial, a67697, trivial⟩

theorem a67699 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1692.g67699 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67700 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1692.g67700 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67701 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1692.g67701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67702 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67702 ⟨trivial, a67701, trivial⟩

theorem a67703 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1692.g67703 ⟨trivial, a67702, trivial, a67700, trivial⟩

theorem a67704 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67704 ⟨trivial, a67703, trivial⟩

theorem a67705 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1692.g67705 ⟨trivial, a67704, trivial, trivial, trivial, trivial, trivial, a67699, trivial⟩

theorem a67706 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1692.g67706 ⟨a67705, a67698, trivial, trivial, trivial, trivial, a67687, trivial⟩

theorem a67707 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1692.g67707 ⟨a67706, a67678, trivial, trivial, a67653, trivial⟩

theorem a67708 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1692.g67708 ⟨a67707, a67625, trivial⟩

theorem a67709 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1692.g67709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67710 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1692.g67710 ⟨a67709, trivial, trivial⟩

theorem a67711 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67711 ⟨trivial, a67710, trivial⟩

theorem a67712 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1692.g67712 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67713 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1692.g67713 ⟨a67712, a67711, trivial⟩

theorem a67714 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67714 ⟨trivial, a67713, trivial⟩

theorem a67715 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1692.g67715 ⟨a67714, a67708, trivial⟩

theorem a67716 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1692.g67716 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67717 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1692.g67717 ⟨trivial, trivial, a67716, trivial⟩

theorem a67718 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1692.g67718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67719 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1692.g67719 ⟨trivial, a67718, trivial⟩

theorem a67720 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1693.g67720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1693.g67721 ⟨a67720, a67719, trivial, trivial, trivial⟩

theorem a67722 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67722 ⟨trivial, a67721, trivial⟩

theorem a67723 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1693.g67723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67724 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1693.g67724 ⟨a67723, a67722, trivial⟩

theorem a67725 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1693.g67725 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67726 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1693.g67726 ⟨a67725, a67724, trivial⟩

theorem a67727 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67727 ⟨trivial, a67726, trivial⟩

theorem a67728 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1693.g67728 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67729 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67729 ⟨trivial, a67728, trivial⟩

theorem a67730 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67730 ⟨trivial, a67729, trivial⟩

theorem a67731 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67731 ⟨trivial, a67730, trivial⟩

theorem a67732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1693.g67732 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67733 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67733 ⟨trivial, a67732, trivial⟩

theorem a67734 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67734 ⟨trivial, a67733, trivial⟩

theorem a67735 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1693.g67735 ⟨trivial, trivial, a67734, trivial⟩

theorem a67736 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67736 ⟨trivial, a67735, trivial⟩

theorem a67737 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1693.g67737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67738 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1693.g67738 ⟨a67737, a67736, trivial, trivial, trivial, trivial, a67731, trivial⟩

theorem a67739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1693.g67739 ⟨a67738, a67727, a67717, trivial, trivial⟩

theorem a67740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1693.g67740 ⟨a67739, trivial, trivial⟩

theorem a67741 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1693.g67741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67742 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1693.g67742 ⟨a67741, trivial, trivial, trivial⟩

theorem a67743 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67743 ⟨trivial, a67742, trivial⟩

theorem a67744 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67744 ⟨trivial, a67743, trivial⟩

theorem a67745 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1693.g67745 ⟨trivial, trivial, a67744, trivial⟩

theorem a67746 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1693.g67746 ⟨trivial, trivial, trivial⟩

theorem a67747 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1693.g67747 ⟨trivial, a67746, trivial, trivial⟩

theorem a67748 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1693.g67748 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67749 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67749 ⟨trivial, a67748, trivial⟩

theorem a67750 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67750 ⟨trivial, a67749, trivial⟩

theorem a67751 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67751 ⟨trivial, a67750, trivial⟩

theorem a67752 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67752 ⟨trivial, a67751, trivial⟩

theorem a67753 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1693.g67753 ⟨trivial, trivial, trivial, trivial⟩

theorem a67754 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1693.g67754 ⟨trivial, trivial, trivial, a67753, trivial⟩

theorem a67755 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1693.g67755 ⟨trivial, trivial, trivial, trivial⟩

theorem a67756 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67756 ⟨trivial, a67755, trivial⟩

theorem a67757 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67757 ⟨trivial, a67756, trivial⟩

theorem a67758 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1693.g67758 ⟨trivial, a67757, trivial⟩

theorem a67759 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1693.g67759 ⟨trivial, trivial, trivial, trivial⟩

theorem a67760 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67760 ⟨trivial, a67759, trivial⟩

theorem a67761 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1694.g67761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67762 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 62 Block1694.g67762 ⟨a67761, a67760, a67758, trivial, trivial, trivial, trivial, trivial, a67754, trivial⟩

theorem a67763 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1694.g67763 ⟨a67762, a67752, a67747, trivial, trivial, a67745, trivial⟩

theorem a67764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1694.g67764 ⟨a67763, trivial, trivial⟩

theorem a67765 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67765 ⟨trivial, a67764, trivial⟩

theorem a67766 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1694.g67766 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67767 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67767 ⟨trivial, a67766, trivial⟩

theorem a67768 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67768 ⟨trivial, a67767, trivial⟩

theorem a67769 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67769 ⟨trivial, a67768, trivial⟩

theorem a67770 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67770 ⟨trivial, a67769, trivial⟩

theorem a67771 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1694.g67771 ⟨trivial, a67770, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67772 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1694.g67772 ⟨a67771, trivial, trivial⟩

theorem a67773 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1694.g67773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67774 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1694.g67774 ⟨a67773, trivial, trivial, trivial⟩

theorem a67775 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67775 ⟨trivial, a67774, trivial⟩

theorem a67776 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67776 ⟨trivial, a67775, trivial⟩

theorem a67777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67777 ⟨trivial, a67776, trivial⟩

theorem a67778 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67778 ⟨trivial, a67777, trivial⟩

theorem a67779 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1694.g67779 ⟨trivial, trivial, trivial, trivial⟩

theorem a67780 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67780 ⟨trivial, a67779, trivial⟩

theorem a67781 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1694.g67781 ⟨trivial, a67780, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67782 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1694.g67782 ⟨a67781, a67778, trivial, trivial⟩

theorem a67783 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67783 ⟨trivial, a67782, trivial⟩

theorem a67784 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1694.g67784 ⟨trivial, trivial, trivial⟩

theorem a67785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1694.g67785 ⟨trivial, trivial, a67784, trivial⟩

theorem a67786 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67786 ⟨trivial, a67785, trivial⟩

theorem a67787 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1694.g67787 ⟨trivial, a67786, trivial, trivial, trivial⟩

theorem a67788 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67788 ⟨trivial, a67787, trivial⟩

theorem a67789 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1694.g67789 ⟨trivial, a67788, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67790 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1694.g67790 ⟨a67789, a67783, trivial, trivial, trivial, a67772, trivial⟩

theorem a67791 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1694.g67791 ⟨a67790, a67765, a67740, trivial⟩

theorem a67792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1694.g67792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67793 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1694.g67793 ⟨a67792, trivial, trivial⟩

theorem a67794 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1694.g67794 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1694.g67795 ⟨a67794, a67793, trivial⟩

theorem a67796 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1694.g67796 ⟨trivial, trivial, a67795, trivial⟩

theorem a67797 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1694.g67797 ⟨trivial, trivial, trivial, trivial⟩

theorem a67798 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1694.g67798 ⟨trivial, a67797, trivial⟩

theorem a67799 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1694.g67799 ⟨trivial, trivial, trivial⟩

theorem a67800 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67800 ⟨trivial, a67799, trivial⟩

theorem a67801 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1695.g67801 ⟨trivial, trivial, trivial, trivial⟩

theorem a67802 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67802 ⟨trivial, a67801, trivial⟩

theorem a67803 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67803 ⟨trivial, a67802, trivial⟩

theorem a67804 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1695.g67804 ⟨trivial, a67803, trivial, trivial⟩

theorem a67805 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1695.g67805 ⟨trivial, trivial, a67804, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67806 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block1695.g67806 ⟨a67805, a67800, a67798, trivial, trivial, trivial, trivial⟩

theorem a67807 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1695.g67807 ⟨a67806, trivial, trivial⟩

theorem a67808 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1695.g67808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67809 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1695.g67809 ⟨a67808, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1695.g67810 ⟨a67809, trivial, trivial⟩

theorem a67811 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67811 ⟨trivial, a67810, trivial⟩

theorem a67812 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1695.g67812 ⟨trivial, trivial, trivial, trivial⟩

theorem a67813 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1695.g67813 ⟨trivial, trivial, trivial⟩

theorem a67814 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1695.g67814 ⟨trivial, a67813, trivial, trivial⟩

theorem a67815 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67815 ⟨trivial, a67814, trivial⟩

theorem a67816 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1695.g67816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67817 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1695.g67817 ⟨a67816, a67815, trivial, trivial, trivial, a67812, trivial⟩

theorem a67818 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1695.g67818 ⟨a67817, a67811, a67807, trivial⟩

theorem a67819 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67819 ⟨trivial, a67818, trivial⟩

theorem a67820 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1695.g67820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67821 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1695.g67821 ⟨a67820, trivial, trivial⟩

theorem a67822 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1695.g67822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67823 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1695.g67823 ⟨a67822, trivial, trivial⟩

theorem a67824 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67824 ⟨trivial, a67823, trivial⟩

theorem a67825 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1695.g67825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67826 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1695.g67826 ⟨a67825, a67824, trivial, a67821, trivial⟩

theorem a67827 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1695.g67827 ⟨trivial, trivial, trivial, trivial⟩

theorem a67828 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67828 ⟨trivial, a67827, trivial⟩

theorem a67829 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67829 ⟨trivial, a67828, trivial⟩

theorem a67830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67830 ⟨trivial, a67829, trivial⟩

theorem a67831 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67831 ⟨trivial, a67830, trivial⟩

theorem a67832 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1695.g67832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67833 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1695.g67833 ⟨a67832, a67831, trivial, trivial⟩

theorem a67834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1695.g67834 ⟨trivial, trivial, trivial⟩

theorem a67835 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67835 ⟨trivial, a67834, trivial⟩

theorem a67836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67836 ⟨trivial, a67835, trivial⟩

theorem a67837 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1695.g67837 ⟨trivial, a67836, trivial⟩

theorem a67838 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1695.g67838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67839 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1695.g67839 ⟨a67838, a67837, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
