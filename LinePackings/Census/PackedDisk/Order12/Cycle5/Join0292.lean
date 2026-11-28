module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1168
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1169
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1170
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1171
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0291

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a46720 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1168.g46720 ⟨trivial, trivial, trivial, trivial⟩

theorem a46721 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1168.g46721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46722 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1168.g46722 ⟨a46721, a46720, trivial⟩

theorem a46723 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46723 ⟨trivial, a46722, trivial⟩

theorem a46724 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1168.g46724 ⟨trivial, trivial, trivial, trivial⟩

theorem a46725 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46725 ⟨trivial, a46724, trivial⟩

theorem a46726 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1168.g46726 ⟨trivial, a46725, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46727 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1168.g46727 ⟨a46726, a46723, trivial, trivial, a46719, trivial⟩

theorem a46728 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1168.g46728 ⟨a46727, a46718, trivial⟩

theorem a46729 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1168.g46729 ⟨trivial, trivial, trivial, trivial⟩

theorem a46730 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1168.g46730 ⟨trivial, trivial, trivial⟩

theorem a46731 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46731 ⟨trivial, a46730, trivial⟩

theorem a46732 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1168.g46732 ⟨trivial, a46731, trivial, trivial⟩

theorem a46733 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46733 ⟨trivial, a46732, trivial⟩

theorem a46734 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1168.g46734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46735 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1168.g46735 ⟨a46734, a46733, trivial, trivial, a46729, trivial⟩

theorem a46736 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1168.g46736 ⟨a46735, a46728, trivial⟩

theorem a46737 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46737 ⟨trivial, a46736, trivial⟩

theorem a46738 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1168.g46738 ⟨trivial, trivial, trivial⟩

theorem a46739 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1168.g46739 ⟨trivial, trivial, trivial⟩

theorem a46740 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46740 ⟨trivial, a46739, trivial⟩

theorem a46741 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1168.g46741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46742 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1168.g46742 ⟨a46741, a46740, a46738, trivial⟩

theorem a46743 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1168.g46743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46744 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1168.g46744 ⟨a46743, trivial, trivial, trivial⟩

theorem a46745 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46745 ⟨trivial, a46744, trivial⟩

theorem a46746 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46746 ⟨trivial, a46745, trivial⟩

theorem a46747 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1168.g46747 ⟨trivial, trivial, trivial⟩

theorem a46748 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1168.g46748 ⟨trivial, a46747, trivial, trivial, trivial, trivial, trivial⟩

theorem a46749 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1168.g46749 ⟨a46748, a46746, trivial, trivial⟩

theorem a46750 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1168.g46750 ⟨trivial, trivial, trivial⟩

theorem a46751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1168.g46751 ⟨trivial, trivial, trivial⟩

theorem a46752 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46752 ⟨trivial, a46751, trivial⟩

theorem a46753 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1168.g46753 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46754 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1168.g46754 ⟨a46753, a46752, a46750, trivial⟩

theorem a46755 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46755 ⟨trivial, a46754, trivial⟩

theorem a46756 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1168.g46756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46757 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1168.g46757 ⟨a46756, a46755, a46749, trivial⟩

theorem a46758 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1168.g46758 ⟨trivial, a46757, trivial⟩

theorem a46759 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1168.g46759 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46760 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1169.g46760 ⟨trivial, trivial, trivial, trivial⟩

theorem a46761 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1169.g46761 ⟨a46760, trivial⟩

theorem a46762 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1169.g46762 ⟨trivial, a46761, trivial, trivial, trivial⟩

theorem a46763 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1169.g46763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46764 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1169.g46764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46765 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1169.g46765 ⟨trivial, a46764, trivial⟩

theorem a46766 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1169.g46766 ⟨trivial, a46765, trivial, a46763, trivial⟩

theorem a46767 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1169.g46767 ⟨trivial, a46766, trivial⟩

theorem a46768 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1169.g46768 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46769 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1169.g46769 ⟨a46768, trivial⟩

theorem a46770 : GoodAt (mkPar 12 5) tab12 [7, 5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1169.g46770 ⟨a46769, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46771 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 54 Block1169.g46771 ⟨a46770, a46767, trivial, trivial, a46762, trivial, trivial, a46759, trivial⟩

theorem a46772 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1169.g46772 ⟨a46771, a46758, trivial, trivial, trivial, a46742, trivial⟩

theorem a46773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1169.g46773 ⟨a46772, a46737, trivial, trivial, a46707, trivial⟩

theorem a46774 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1169.g46774 ⟨a46773, a46686, trivial⟩

theorem a46775 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1169.g46775 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1169.g46776 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46777 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1169.g46777 ⟨trivial, a46776, trivial⟩

theorem a46778 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1169.g46778 ⟨trivial, a46777, a46775, trivial⟩

theorem a46779 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1169.g46779 ⟨trivial, trivial, a46778, trivial⟩

theorem a46780 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1169.g46780 ⟨a46779, trivial⟩

theorem a46781 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1169.g46781 ⟨a46780, trivial, trivial, trivial⟩

theorem a46782 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1169.g46782 ⟨a46781, trivial, trivial⟩

theorem a46783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1169.g46783 ⟨a46782, trivial⟩

theorem a46784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1169.g46784 ⟨trivial, trivial, trivial⟩

theorem a46785 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1169.g46785 ⟨trivial, trivial, a46784, trivial⟩

theorem a46786 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1169.g46786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46787 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1169.g46787 ⟨a46786, a46785, trivial⟩

theorem a46788 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1169.g46788 ⟨trivial, trivial, trivial⟩

theorem a46789 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1169.g46789 ⟨trivial, trivial, a46788, trivial⟩

theorem a46790 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1169.g46790 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46791 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1169.g46791 ⟨trivial, a46790, trivial⟩

theorem a46792 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1169.g46792 ⟨trivial, a46791, trivial, trivial, trivial, trivial, trivial⟩

theorem a46793 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1169.g46793 ⟨a46792, a46789, trivial⟩

theorem a46794 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1169.g46794 ⟨trivial, a46793, trivial⟩

theorem a46795 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1169.g46795 ⟨trivial, trivial, trivial, trivial⟩

theorem a46796 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1169.g46796 ⟨trivial, trivial, trivial, trivial⟩

theorem a46797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1169.g46797 ⟨trivial, trivial, trivial, a46796, trivial⟩

theorem a46798 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1169.g46798 ⟨trivial, a46797, trivial⟩

theorem a46799 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1169.g46799 ⟨trivial, a46798, trivial, trivial⟩

theorem a46800 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1170.g46800 ⟨a46799, trivial⟩

theorem a46801 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1170.g46801 ⟨trivial, a46800, trivial, trivial, trivial, a46795, trivial⟩

theorem a46802 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1170.g46802 ⟨a46801, a46794, trivial, trivial, a46787, trivial⟩

theorem a46803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1170.g46803 ⟨a46802, trivial, trivial⟩

theorem a46804 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1170.g46804 ⟨a46803, a46783, trivial⟩

theorem a46805 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1170.g46805 ⟨trivial, trivial, trivial⟩

theorem a46806 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46806 ⟨trivial, a46805, trivial⟩

theorem a46807 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1170.g46807 ⟨trivial, a46806, trivial, trivial, trivial⟩

theorem a46808 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1170.g46808 ⟨a46807, trivial, trivial⟩

theorem a46809 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1170.g46809 ⟨trivial, trivial, trivial⟩

theorem a46810 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46810 ⟨trivial, a46809, trivial⟩

theorem a46811 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1170.g46811 ⟨trivial, a46810, trivial, trivial⟩

theorem a46812 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1170.g46812 ⟨trivial, trivial, trivial⟩

theorem a46813 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46813 ⟨trivial, a46812, trivial⟩

theorem a46814 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1170.g46814 ⟨trivial, a46813, trivial, trivial⟩

theorem a46815 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46815 ⟨trivial, a46814, trivial⟩

theorem a46816 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1170.g46816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46817 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46817 ⟨trivial, a46816, trivial⟩

theorem a46818 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1170.g46818 ⟨trivial, a46817, trivial, trivial⟩

theorem a46819 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1170.g46819 ⟨a46818, trivial⟩

theorem a46820 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46820 ⟨trivial, a46819, trivial⟩

theorem a46821 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1170.g46821 ⟨trivial, trivial, a46820, trivial, trivial, trivial, trivial, trivial⟩

theorem a46822 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1170.g46822 ⟨a46821, a46815, trivial, trivial, a46811, trivial⟩

theorem a46823 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1170.g46823 ⟨a46822, trivial, trivial, a46808, trivial⟩

theorem a46824 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1170.g46824 ⟨a46823, a46804, trivial⟩

theorem a46825 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1170.g46825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1170.g46826 ⟨a46825, trivial, trivial, trivial⟩

theorem a46827 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1170.g46827 ⟨a46826, trivial, trivial⟩

theorem a46828 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1170.g46828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46829 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1170.g46829 ⟨a46828, trivial, trivial⟩

theorem a46830 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46830 ⟨trivial, a46829, trivial⟩

theorem a46831 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1170.g46831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46832 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1170.g46832 ⟨a46831, a46830, trivial, trivial, trivial, trivial⟩

theorem a46833 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1170.g46833 ⟨a46832, a46827, trivial⟩

theorem a46834 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1170.g46834 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1170.g46835 ⟨a46834, trivial, trivial⟩

theorem a46836 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46836 ⟨trivial, a46835, trivial⟩

theorem a46837 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1170.g46837 ⟨trivial, trivial, trivial, trivial⟩

theorem a46838 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1170.g46838 ⟨trivial, trivial, trivial, trivial⟩

theorem a46839 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1170.g46839 ⟨trivial, a46838, trivial⟩

theorem a46840 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1171.g46840 ⟨trivial, a46839, trivial, trivial, trivial, a46837, trivial⟩

theorem a46841 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1171.g46841 ⟨a46840, a46836, a46833, trivial⟩

theorem a46842 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1171.g46842 ⟨trivial, trivial, trivial⟩

theorem a46843 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1171.g46843 ⟨trivial, a46842, trivial, trivial, trivial, trivial, trivial⟩

theorem a46844 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1171.g46844 ⟨a46843, trivial, trivial, trivial⟩

theorem a46845 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1171.g46845 ⟨a46844, trivial, trivial⟩

theorem a46846 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1171.g46846 ⟨trivial, trivial, trivial⟩

theorem a46847 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46847 ⟨trivial, a46846, trivial⟩

theorem a46848 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1171.g46848 ⟨trivial, a46847, trivial, trivial, trivial, trivial⟩

theorem a46849 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1171.g46849 ⟨a46848, a46845, trivial⟩

theorem a46850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1171.g46850 ⟨trivial, trivial, trivial, trivial⟩

theorem a46851 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1171.g46851 ⟨trivial, trivial, trivial, trivial⟩

theorem a46852 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46852 ⟨trivial, a46851, trivial⟩

theorem a46853 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1171.g46853 ⟨trivial, a46852, trivial, trivial, a46850, trivial⟩

theorem a46854 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1171.g46854 ⟨a46853, a46849, trivial⟩

theorem a46855 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46855 ⟨trivial, a46854, trivial⟩

theorem a46856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1171.g46856 ⟨trivial, trivial, trivial⟩

theorem a46857 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46857 ⟨trivial, a46856, trivial⟩

theorem a46858 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1171.g46858 ⟨trivial, a46857, trivial, trivial⟩

theorem a46859 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1171.g46859 ⟨trivial, trivial, trivial, trivial⟩

theorem a46860 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46860 ⟨trivial, a46859, trivial⟩

theorem a46861 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1171.g46861 ⟨trivial, a46860, trivial, a46858, trivial⟩

theorem a46862 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1171.g46862 ⟨trivial, trivial, trivial⟩

theorem a46863 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46863 ⟨trivial, a46862, trivial⟩

theorem a46864 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46864 ⟨trivial, a46863, trivial⟩

theorem a46865 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1171.g46865 ⟨trivial, trivial, trivial⟩

theorem a46866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46866 ⟨trivial, a46865, trivial⟩

theorem a46867 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1171.g46867 ⟨trivial, a46866, trivial, trivial⟩

theorem a46868 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1171.g46868 ⟨trivial, trivial, trivial, trivial⟩

theorem a46869 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46869 ⟨trivial, a46868, trivial⟩

theorem a46870 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1171.g46870 ⟨trivial, a46869, a46867, trivial⟩

theorem a46871 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46871 ⟨trivial, a46870, trivial⟩

theorem a46872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1171.g46872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46873 ⟨trivial, a46872, trivial⟩

theorem a46874 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1171.g46874 ⟨trivial, a46873, trivial, trivial⟩

theorem a46875 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1171.g46875 ⟨a46874, trivial⟩

theorem a46876 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1171.g46876 ⟨trivial, a46875, trivial⟩

theorem a46877 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1171.g46877 ⟨trivial, a46876, trivial, trivial⟩

theorem a46878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1171.g46878 ⟨trivial, trivial, trivial, trivial⟩

theorem a46879 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1171.g46879 ⟨trivial, trivial, a46878, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
