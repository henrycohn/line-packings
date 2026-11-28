module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2416
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2417
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2418
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2419
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0603

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a96640 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2416.g96640 ⟨a96639, trivial⟩

theorem a96641 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2416.g96641 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96642 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2416.g96642 ⟨trivial, a96641, trivial⟩

theorem a96643 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2416.g96643 ⟨trivial, a96642, trivial⟩

theorem a96644 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2416.g96644 ⟨trivial, trivial, a96643, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96645 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2416.g96645 ⟨a96644, a96640, a96636, trivial, trivial, trivial, a96631, trivial⟩

theorem a96646 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2416.g96646 ⟨a96645, a96626, trivial, trivial, a96621, trivial⟩

theorem a96647 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2416.g96647 ⟨a96646, a96605, trivial⟩

theorem a96648 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2416.g96648 ⟨trivial, trivial, trivial⟩

theorem a96649 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2416.g96649 ⟨trivial, a96648, trivial, trivial, trivial, trivial⟩

theorem a96650 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2416.g96650 ⟨a96649, trivial, trivial⟩

theorem a96651 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2416.g96651 ⟨trivial, a96650, trivial⟩

theorem a96652 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2416.g96652 ⟨trivial, a96651, trivial⟩

theorem a96653 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2416.g96653 ⟨a96652, a96647, trivial⟩

theorem a96654 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2416.g96654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96655 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2416.g96655 ⟨a96654, trivial⟩

theorem a96656 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2416.g96656 ⟨trivial, a96655, trivial, trivial, trivial, trivial⟩

theorem a96657 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2416.g96657 ⟨a96656, trivial, trivial, trivial⟩

theorem a96658 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2416.g96658 ⟨trivial, trivial, a96657, trivial⟩

theorem a96659 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2416.g96659 ⟨trivial, trivial, a96658, trivial⟩

theorem a96660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2416.g96660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96661 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2416.g96661 ⟨a96660, a96659, trivial⟩

theorem a96662 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2416.g96662 ⟨trivial, trivial, trivial, trivial⟩

theorem a96663 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2416.g96663 ⟨trivial, trivial, trivial⟩

theorem a96664 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2416.g96664 ⟨trivial, trivial, trivial⟩

theorem a96665 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2416.g96665 ⟨trivial, a96664, trivial⟩

theorem a96666 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2416.g96666 ⟨trivial, a96665, a96663, trivial, trivial, a96662, trivial⟩

theorem a96667 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2416.g96667 ⟨a96666, a96661, trivial⟩

theorem a96668 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2416.g96668 ⟨trivial, trivial, trivial⟩

theorem a96669 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2416.g96669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96670 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2416.g96670 ⟨a96669, trivial, trivial⟩

theorem a96671 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2416.g96671 ⟨trivial, a96670, trivial⟩

theorem a96672 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2416.g96672 ⟨trivial, a96671, trivial, a96668, trivial⟩

theorem a96673 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2416.g96673 ⟨trivial, trivial, trivial⟩

theorem a96674 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2416.g96674 ⟨trivial, a96673, trivial⟩

theorem a96675 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2416.g96675 ⟨trivial, a96674, trivial, a96672, trivial⟩

theorem a96676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2416.g96676 ⟨trivial, trivial, trivial, trivial⟩

theorem a96677 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2416.g96677 ⟨trivial, a96676, trivial⟩

theorem a96678 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2416.g96678 ⟨trivial, a96677, trivial, trivial⟩

theorem a96679 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2416.g96679 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96680 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2417.g96680 ⟨a96679, a96678, trivial⟩

theorem a96681 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2417.g96681 ⟨trivial, trivial, trivial, trivial⟩

theorem a96682 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2417.g96682 ⟨trivial, trivial, trivial⟩

theorem a96683 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2417.g96683 ⟨trivial, a96682, trivial⟩

theorem a96684 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2417.g96684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96685 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2417.g96685 ⟨a96684, a96683, trivial, trivial, trivial, a96681, trivial⟩

theorem a96686 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2417.g96686 ⟨a96685, a96680, trivial⟩

theorem a96687 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2417.g96687 ⟨trivial, a96686, trivial⟩

theorem a96688 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2417.g96688 ⟨trivial, trivial, trivial, trivial⟩

theorem a96689 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2417.g96689 ⟨trivial, trivial, trivial, trivial⟩

theorem a96690 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2417.g96690 ⟨trivial, trivial, trivial, trivial⟩

theorem a96691 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2417.g96691 ⟨a96690, trivial⟩

theorem a96692 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2417.g96692 ⟨trivial, a96691, trivial, trivial, trivial⟩

theorem a96693 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2417.g96693 ⟨trivial, trivial, trivial, a96692, trivial⟩

theorem a96694 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2417.g96694 ⟨trivial, trivial, trivial⟩

theorem a96695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2417.g96695 ⟨trivial, trivial, trivial⟩

theorem a96696 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2417.g96696 ⟨trivial, a96695, trivial⟩

theorem a96697 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2417.g96697 ⟨trivial, a96696, a96694, trivial⟩

theorem a96698 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2417.g96698 ⟨trivial, a96697, trivial⟩

theorem a96699 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2417.g96699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96700 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 102 Block2417.g96700 ⟨a96699, a96698, trivial, trivial, a96693, a96689, trivial, trivial, a96688, trivial⟩

theorem a96701 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2417.g96701 ⟨a96700, a96687, a96675, trivial, trivial, a96667, trivial⟩

theorem a96702 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2417.g96702 ⟨a96701, trivial, trivial⟩

theorem a96703 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2417.g96703 ⟨trivial, trivial, trivial, trivial⟩

theorem a96704 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2417.g96704 ⟨trivial, a96703, trivial⟩

theorem a96705 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2417.g96705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96706 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2417.g96706 ⟨a96705, trivial, a96704, trivial⟩

theorem a96707 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2417.g96707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2417.g96708 ⟨a96707, trivial, trivial⟩

theorem a96709 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2417.g96709 ⟨trivial, a96708, trivial⟩

theorem a96710 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2417.g96710 ⟨trivial, a96709, trivial, trivial⟩

theorem a96711 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2417.g96711 ⟨trivial, trivial, a96710, trivial⟩

theorem a96712 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2417.g96712 ⟨trivial, trivial, trivial⟩

theorem a96713 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2417.g96713 ⟨trivial, a96712, trivial, trivial⟩

theorem a96714 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2417.g96714 ⟨trivial, a96713, trivial⟩

theorem a96715 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2417.g96715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96716 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2417.g96716 ⟨a96715, a96714, trivial⟩

theorem a96717 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2417.g96717 ⟨trivial, a96716, trivial⟩

theorem a96718 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2417.g96718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2417.g96719 ⟨trivial, trivial, trivial, trivial⟩

theorem a96720 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96720 ⟨trivial, a96719, trivial⟩

theorem a96721 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2418.g96721 ⟨trivial, a96720, trivial, trivial⟩

theorem a96722 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2418.g96722 ⟨trivial, trivial, a96721, trivial⟩

theorem a96723 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2418.g96723 ⟨trivial, trivial, trivial, trivial⟩

theorem a96724 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96724 ⟨trivial, a96723, trivial⟩

theorem a96725 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 734 Block2418.g96725 ⟨trivial, a96724, trivial, trivial, a96722, trivial, trivial, trivial, trivial, a96718, trivial⟩

theorem a96726 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2418.g96726 ⟨a96725, a96717, a96711, trivial, trivial, a96706, trivial⟩

theorem a96727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2418.g96727 ⟨a96726, trivial, trivial⟩

theorem a96728 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96728 ⟨trivial, a96727, trivial⟩

theorem a96729 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2418.g96729 ⟨trivial, trivial, trivial, trivial⟩

theorem a96730 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96730 ⟨trivial, a96729, trivial⟩

theorem a96731 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2418.g96731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96732 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2418.g96732 ⟨a96731, a96730, trivial⟩

theorem a96733 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96733 ⟨trivial, a96732, trivial⟩

theorem a96734 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2418.g96734 ⟨trivial, trivial, trivial, trivial⟩

theorem a96735 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96735 ⟨trivial, a96734, trivial⟩

theorem a96736 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2418.g96736 ⟨trivial, a96735, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96737 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2418.g96737 ⟨a96736, a96733, trivial, trivial⟩

theorem a96738 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2418.g96738 ⟨trivial, trivial, trivial⟩

theorem a96739 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2418.g96739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2418.g96740 ⟨a96739, a96738, trivial⟩

theorem a96741 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96741 ⟨trivial, a96740, trivial⟩

theorem a96742 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2418.g96742 ⟨trivial, trivial, trivial, trivial⟩

theorem a96743 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96743 ⟨trivial, a96742, trivial⟩

theorem a96744 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2418.g96744 ⟨trivial, a96743, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96745 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2418.g96745 ⟨a96744, a96741, trivial, trivial⟩

theorem a96746 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96746 ⟨trivial, a96745, trivial⟩

theorem a96747 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2418.g96747 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96748 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96748 ⟨trivial, a96747, trivial⟩

theorem a96749 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2418.g96749 ⟨trivial, a96748, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96750 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2418.g96750 ⟨a96749, a96746, trivial, trivial, trivial, trivial, a96737, trivial⟩

theorem a96751 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2418.g96751 ⟨a96750, a96728, a96702, trivial⟩

theorem a96752 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2418.g96752 ⟨trivial, trivial, trivial⟩

theorem a96753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2418.g96753 ⟨trivial, trivial, trivial, trivial⟩

theorem a96754 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2418.g96754 ⟨trivial, trivial, trivial⟩

theorem a96755 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2418.g96755 ⟨trivial, trivial, trivial⟩

theorem a96756 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2418.g96756 ⟨trivial, a96755, trivial⟩

theorem a96757 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2418.g96757 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96758 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2418.g96758 ⟨a96757, a96756, a96754, trivial, trivial, a96753, trivial⟩

theorem a96759 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2418.g96759 ⟨a96758, a96752, trivial⟩

theorem a96760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96760 ⟨trivial, a96759, trivial⟩

theorem a96761 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2419.g96761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96762 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2419.g96762 ⟨a96761, trivial, trivial⟩

theorem a96763 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2419.g96763 ⟨trivial, trivial, trivial, trivial⟩

theorem a96764 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96764 ⟨trivial, a96763, trivial⟩

theorem a96765 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2419.g96765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96766 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2419.g96766 ⟨a96765, a96764, trivial, trivial, trivial, a96762, trivial⟩

theorem a96767 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2419.g96767 ⟨a96766, a96760, trivial, trivial⟩

theorem a96768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2419.g96768 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96769 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2419.g96769 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96770 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96770 ⟨trivial, a96769, trivial⟩

theorem a96771 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2419.g96771 ⟨trivial, a96770, trivial, trivial, a96768, trivial⟩

theorem a96772 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2419.g96772 ⟨a96771, a96767, trivial⟩

theorem a96773 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2419.g96773 ⟨trivial, trivial, trivial⟩

theorem a96774 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2419.g96774 ⟨trivial, trivial, trivial⟩

theorem a96775 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2419.g96775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96776 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2419.g96776 ⟨a96775, a96774, trivial, trivial, trivial, trivial⟩

theorem a96777 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2419.g96777 ⟨a96776, a96773, trivial⟩

theorem a96778 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2419.g96778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2419.g96779 ⟨a96778, trivial, trivial, trivial⟩

theorem a96780 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2419.g96780 ⟨trivial, trivial, trivial, trivial⟩

theorem a96781 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96781 ⟨trivial, a96780, trivial⟩

theorem a96782 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96782 ⟨trivial, a96781, trivial⟩

theorem a96783 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96783 ⟨trivial, a96782, trivial⟩

theorem a96784 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2419.g96784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96785 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2419.g96785 ⟨a96784, trivial, trivial⟩

theorem a96786 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96786 ⟨trivial, a96785, trivial⟩

theorem a96787 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2419.g96787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96788 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2419.g96788 ⟨trivial, trivial, trivial⟩

theorem a96789 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2419.g96789 ⟨trivial, a96788, trivial, trivial, trivial, trivial, trivial, a96787, trivial⟩

theorem a96790 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2419.g96790 ⟨a96789, a96786, a96783, trivial, trivial, a96779, trivial⟩

theorem a96791 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2419.g96791 ⟨a96790, a96777, trivial⟩

theorem a96792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96792 ⟨trivial, a96791, trivial⟩

theorem a96793 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2419.g96793 ⟨trivial, trivial, trivial⟩

theorem a96794 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2419.g96794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96795 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2419.g96795 ⟨a96794, a96793, trivial⟩

theorem a96796 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2419.g96796 ⟨trivial, trivial, trivial⟩

theorem a96797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2419.g96797 ⟨trivial, trivial, trivial⟩

theorem a96798 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2419.g96798 ⟨trivial, a96797, trivial⟩

theorem a96799 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2419.g96799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
