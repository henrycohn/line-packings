module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2068
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2069
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2070
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2071
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0512
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0513
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0514
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0515
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0516

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a82720 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2068.g82720 ⟨a82719, a82717, trivial⟩

theorem a82721 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2068.g82721 ⟨trivial, trivial, trivial⟩

theorem a82722 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82722 ⟨trivial, a82721, trivial⟩

theorem a82723 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2068.g82723 ⟨trivial, a82722, trivial, trivial, trivial⟩

theorem a82724 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2068.g82724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82725 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82725 ⟨trivial, a82724, trivial⟩

theorem a82726 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2068.g82726 ⟨trivial, a82725, trivial, trivial, a82723, trivial⟩

theorem a82727 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2068.g82727 ⟨trivial, trivial, trivial, trivial⟩

theorem a82728 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82728 ⟨trivial, a82727, trivial⟩

theorem a82729 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2068.g82729 ⟨trivial, a82728, trivial, trivial, trivial, trivial⟩

theorem a82730 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2068.g82730 ⟨trivial, trivial, trivial, trivial⟩

theorem a82731 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82731 ⟨trivial, a82730, trivial⟩

theorem a82732 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2068.g82732 ⟨trivial, a82731, trivial, trivial, trivial, trivial⟩

theorem a82733 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82733 ⟨trivial, a82732, trivial⟩

theorem a82734 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2068.g82734 ⟨trivial, a82733, trivial, a82729, trivial⟩

theorem a82735 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2068.g82735 ⟨a82734, trivial⟩

theorem a82736 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2068.g82736 ⟨trivial, trivial, trivial, trivial⟩

theorem a82737 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2068.g82737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82738 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2068.g82738 ⟨a82737, a82736, trivial, trivial⟩

theorem a82739 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2068.g82739 ⟨trivial, trivial, trivial⟩

theorem a82740 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2068.g82740 ⟨trivial, a82739, trivial, trivial⟩

theorem a82741 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2068.g82741 ⟨trivial, a82740, a82738, trivial⟩

theorem a82742 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82742 ⟨trivial, a82741, trivial⟩

theorem a82743 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2068.g82743 ⟨trivial, a82742, trivial, trivial, trivial, trivial⟩

theorem a82744 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2068.g82744 ⟨trivial, trivial, trivial, trivial⟩

theorem a82745 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2068.g82745 ⟨trivial, trivial, trivial, trivial⟩

theorem a82746 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2068.g82746 ⟨trivial, trivial, a82745, trivial⟩

theorem a82747 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82747 ⟨trivial, a82746, trivial⟩

theorem a82748 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2068.g82748 ⟨trivial, a82747, a82744, trivial⟩

theorem a82749 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2068.g82749 ⟨trivial, trivial, trivial, trivial⟩

theorem a82750 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2068.g82750 ⟨trivial, trivial, trivial, trivial⟩

theorem a82751 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2068.g82751 ⟨trivial, a82750, a82749, trivial⟩

theorem a82752 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82752 ⟨trivial, a82751, trivial⟩

theorem a82753 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2068.g82753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82754 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2068.g82754 ⟨a82753, a82752, a82748, trivial, trivial, trivial⟩

theorem a82755 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2068.g82755 ⟨trivial, a82754, trivial⟩

theorem a82756 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2068.g82756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82757 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2068.g82757 ⟨a82756, a82755, trivial, trivial, a82743, trivial⟩

theorem a82758 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2068.g82758 ⟨a82757, trivial⟩

theorem a82759 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2068.g82759 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82760 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2069.g82760 ⟨a82759, trivial⟩

theorem a82761 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2069.g82761 ⟨a82760, a82758, a82735, trivial, trivial, trivial, a82726, trivial⟩

theorem a82762 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2069.g82762 ⟨a82761, a82720, a82659, a82641, trivial, trivial, a82628, trivial⟩

theorem a82763 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2069.g82763 ⟨a82762, a82607, a82427, trivial, trivial, a82398, trivial⟩

theorem a82764 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2069.g82764 ⟨a82763, a82339, trivial, trivial, a82175, trivial⟩

theorem a82765 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2069.g82765 ⟨a82764, a82007, trivial⟩

theorem a82766 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2069.g82766 ⟨trivial, trivial, trivial, trivial⟩

theorem a82767 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2069.g82767 ⟨trivial, a82766, trivial⟩

theorem a82768 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2069.g82768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82769 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2069.g82769 ⟨a82768, a82767, trivial, trivial, trivial⟩

theorem a82770 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2069.g82770 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82771 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2069.g82771 ⟨trivial, trivial, trivial, trivial, trivial, a82770, trivial⟩

theorem a82772 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2069.g82772 ⟨a82771, a82769, trivial⟩

theorem a82773 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2069.g82773 ⟨trivial, a82772, trivial⟩

theorem a82774 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2069.g82774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82775 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2069.g82775 ⟨trivial, a82774, trivial⟩

theorem a82776 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2069.g82776 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2069.g82777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82778 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2069.g82778 ⟨trivial, a82777, trivial⟩

theorem a82779 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2069.g82779 ⟨trivial, a82778, a82776, trivial⟩

theorem a82780 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2069.g82780 ⟨trivial, a82779, trivial⟩

theorem a82781 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2069.g82781 ⟨trivial, a82780, trivial, trivial, trivial, trivial, a82775, trivial⟩

theorem a82782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2069.g82782 ⟨a82781, a82773, trivial, trivial, trivial⟩

theorem a82783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2069.g82783 ⟨a82782, trivial, trivial⟩

theorem a82784 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2069.g82784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82785 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2069.g82785 ⟨a82784, trivial, trivial, trivial, trivial⟩

theorem a82786 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2069.g82786 ⟨a82785, a82783, trivial⟩

theorem a82787 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2069.g82787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82788 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2069.g82788 ⟨trivial, a82787, trivial⟩

theorem a82789 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2069.g82789 ⟨trivial, a82788, trivial⟩

theorem a82790 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2069.g82790 ⟨trivial, a82789, trivial, trivial, trivial, trivial, trivial⟩

theorem a82791 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2069.g82791 ⟨a82790, trivial, trivial⟩

theorem a82792 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2069.g82792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2069.g82793 ⟨a82792, trivial, a82791, trivial⟩

theorem a82794 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2069.g82794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82795 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2069.g82795 ⟨a82794, trivial, trivial, trivial⟩

theorem a82796 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2069.g82796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2069.g82797 ⟨a82796, a82795, trivial⟩

theorem a82798 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2069.g82798 ⟨trivial, a82797, trivial⟩

theorem a82799 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2069.g82799 ⟨trivial, trivial, trivial, trivial⟩

theorem a82800 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82800 ⟨trivial, a82799, trivial⟩

theorem a82801 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2070.g82801 ⟨trivial, a82800, trivial, trivial, trivial, trivial, trivial⟩

theorem a82802 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2070.g82802 ⟨a82801, a82798, trivial, trivial⟩

theorem a82803 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2070.g82803 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82804 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2070.g82804 ⟨a82803, a82802, trivial⟩

theorem a82805 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82805 ⟨trivial, a82804, trivial⟩

theorem a82806 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2070.g82806 ⟨trivial, trivial, trivial, trivial⟩

theorem a82807 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2070.g82807 ⟨trivial, trivial, trivial, a82806, trivial⟩

theorem a82808 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2070.g82808 ⟨trivial, trivial, trivial⟩

theorem a82809 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82809 ⟨trivial, a82808, trivial⟩

theorem a82810 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2070.g82810 ⟨trivial, a82809, trivial, trivial, trivial⟩

theorem a82811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2070.g82811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82812 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82812 ⟨trivial, a82811, trivial⟩

theorem a82813 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2070.g82813 ⟨trivial, a82812, a82810, trivial⟩

theorem a82814 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82814 ⟨trivial, a82813, trivial⟩

theorem a82815 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2070.g82815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82816 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2070.g82816 ⟨a82815, a82814, trivial, trivial, trivial, trivial, trivial, a82807, trivial⟩

theorem a82817 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2070.g82817 ⟨a82816, a82805, trivial, trivial, a82793, trivial⟩

theorem a82818 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2070.g82818 ⟨a82817, a82786, trivial⟩

theorem a82819 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2070.g82819 ⟨trivial, trivial, trivial⟩

theorem a82820 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82820 ⟨trivial, a82819, trivial⟩

theorem a82821 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2070.g82821 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82822 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2070.g82822 ⟨a82821, a82820, trivial, trivial, trivial, trivial⟩

theorem a82823 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2070.g82823 ⟨a82822, trivial, trivial, trivial⟩

theorem a82824 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2070.g82824 ⟨trivial, trivial, trivial⟩

theorem a82825 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82825 ⟨trivial, a82824, trivial⟩

theorem a82826 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82826 ⟨trivial, a82825, trivial⟩

theorem a82827 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2070.g82827 ⟨trivial, trivial, trivial⟩

theorem a82828 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2070.g82828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82829 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2070.g82829 ⟨a82828, trivial, a82827, trivial⟩

theorem a82830 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2070.g82830 ⟨trivial, trivial, trivial⟩

theorem a82831 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2070.g82831 ⟨trivial, trivial, trivial⟩

theorem a82832 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82832 ⟨trivial, a82831, trivial⟩

theorem a82833 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2070.g82833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82834 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2070.g82834 ⟨trivial, trivial, trivial, trivial, trivial, a82833, trivial⟩

theorem a82835 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2070.g82835 ⟨a82834, a82832, a82830, trivial, trivial, a82829, trivial⟩

theorem a82836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2070.g82836 ⟨a82835, a82826, trivial, trivial⟩

theorem a82837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2070.g82837 ⟨trivial, a82836, trivial⟩

theorem a82838 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2070.g82838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82839 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2070.g82839 ⟨a82838, trivial, trivial, trivial⟩

theorem a82840 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2071.g82840 ⟨trivial, trivial, trivial⟩

theorem a82841 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82841 ⟨trivial, a82840, trivial⟩

theorem a82842 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2071.g82842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82843 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2071.g82843 ⟨a82842, a82841, trivial, trivial, trivial⟩

theorem a82844 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82844 ⟨trivial, a82843, trivial⟩

theorem a82845 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2071.g82845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82846 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2071.g82846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a82845, trivial⟩

theorem a82847 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2071.g82847 ⟨a82846, a82844, trivial, trivial, trivial, a82839, trivial⟩

theorem a82848 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2071.g82848 ⟨a82847, a82837, a82823, trivial⟩

theorem a82849 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2071.g82849 ⟨trivial, trivial, trivial⟩

theorem a82850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82850 ⟨trivial, a82849, trivial⟩

theorem a82851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82851 ⟨trivial, a82850, trivial⟩

theorem a82852 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2071.g82852 ⟨trivial, trivial, trivial⟩

theorem a82853 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2071.g82853 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82854 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2071.g82854 ⟨a82853, a82852, trivial⟩

theorem a82855 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2071.g82855 ⟨trivial, trivial, trivial⟩

theorem a82856 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2071.g82856 ⟨trivial, trivial, trivial⟩

theorem a82857 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82857 ⟨trivial, a82856, trivial⟩

theorem a82858 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2071.g82858 ⟨trivial, trivial, trivial, trivial⟩

theorem a82859 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2071.g82859 ⟨trivial, trivial, trivial, trivial, trivial, a82858, trivial⟩

theorem a82860 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2071.g82860 ⟨a82859, a82857, a82855, trivial, trivial, a82854, trivial⟩

theorem a82861 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2071.g82861 ⟨a82860, a82851, trivial, trivial⟩

theorem a82862 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2071.g82862 ⟨trivial, trivial, trivial⟩

theorem a82863 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82863 ⟨trivial, a82862, trivial⟩

theorem a82864 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82864 ⟨trivial, a82863, trivial⟩

theorem a82865 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2071.g82865 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82866 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2071.g82866 ⟨a82865, trivial, trivial, trivial⟩

theorem a82867 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2071.g82867 ⟨trivial, trivial, trivial⟩

theorem a82868 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2071.g82868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82869 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2071.g82869 ⟨a82868, trivial, a82867, trivial, trivial, a82866, trivial⟩

theorem a82870 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2071.g82870 ⟨a82869, a82864, trivial, trivial⟩

theorem a82871 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82871 ⟨trivial, a82870, trivial⟩

theorem a82872 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2071.g82872 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82873 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2071.g82873 ⟨a82872, trivial, trivial⟩

theorem a82874 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82874 ⟨trivial, a82873, trivial⟩

theorem a82875 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2071.g82875 ⟨trivial, trivial, trivial, trivial⟩

theorem a82876 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2071.g82876 ⟨trivial, a82875, trivial⟩

theorem a82877 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2071.g82877 ⟨trivial, a82876, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82878 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2071.g82878 ⟨a82877, a82874, trivial, trivial, trivial⟩

theorem a82879 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2071.g82879 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
