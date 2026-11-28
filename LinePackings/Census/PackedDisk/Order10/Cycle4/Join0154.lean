module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0616
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0617
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0618
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0619
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0153

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a24640 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0616.g24640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24641 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0616.g24641 ⟨a24640, a24639, a24637, trivial, trivial⟩

theorem a24642 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0616.g24642 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24643 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0616.g24643 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24644 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0616.g24644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24645 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24645 ⟨trivial, a24644, trivial⟩

theorem a24646 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0616.g24646 ⟨trivial, a24645, trivial, a24643, trivial⟩

theorem a24647 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0616.g24647 ⟨trivial, trivial, trivial, trivial⟩

theorem a24648 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24648 ⟨trivial, a24647, trivial⟩

theorem a24649 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0616.g24649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24650 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0616.g24650 ⟨a24649, a24648, trivial, trivial, trivial⟩

theorem a24651 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24651 ⟨trivial, a24650, trivial⟩

theorem a24652 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0616.g24652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24653 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block0616.g24653 ⟨a24652, a24651, trivial, a24646, a24642, trivial, trivial, a24641, trivial⟩

theorem a24654 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0616.g24654 ⟨a24653, a24636, a24625, a24615, trivial⟩

theorem a24655 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0616.g24655 ⟨trivial, trivial, trivial⟩

theorem a24656 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0616.g24656 ⟨trivial, trivial, trivial, trivial⟩

theorem a24657 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24657 ⟨trivial, a24656, trivial⟩

theorem a24658 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0616.g24658 ⟨trivial, trivial, a24657, trivial⟩

theorem a24659 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0616.g24659 ⟨trivial, trivial, trivial, trivial⟩

theorem a24660 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24660 ⟨trivial, a24659, trivial⟩

theorem a24661 : GoodAt (mkPar 10 4) tab10 [2, 3, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24661 ⟨trivial, a24660, trivial⟩

theorem a24662 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block0616.g24662 ⟨trivial, a24661, a24658, a24655, trivial⟩

theorem a24663 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0616.g24663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24664 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0616.g24664 ⟨a24663, trivial, trivial⟩

theorem a24665 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24665 ⟨trivial, a24664, trivial⟩

theorem a24666 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0616.g24666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24667 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0616.g24667 ⟨a24666, a24665, trivial, trivial⟩

theorem a24668 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0616.g24668 ⟨trivial, trivial, trivial⟩

theorem a24669 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24669 ⟨trivial, a24668, trivial⟩

theorem a24670 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0616.g24670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24671 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0616.g24671 ⟨a24670, a24669, trivial, trivial⟩

theorem a24672 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24672 ⟨trivial, a24671, trivial⟩

theorem a24673 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0616.g24673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24674 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0616.g24674 ⟨a24673, a24672, a24667, trivial⟩

theorem a24675 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0616.g24675 ⟨trivial, trivial, trivial, trivial⟩

theorem a24676 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0616.g24676 ⟨trivial, a24675, trivial⟩

theorem a24677 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0616.g24677 ⟨a24676, trivial⟩

theorem a24678 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0616.g24678 ⟨trivial, trivial, trivial, trivial⟩

theorem a24679 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0616.g24679 ⟨trivial, trivial, trivial, trivial⟩

theorem a24680 : GoodAt (mkPar 10 4) tab10 [1, 2, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0617.g24680 ⟨trivial, a24679, trivial⟩

theorem a24681 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0617.g24681 ⟨trivial, a24680, a24678, trivial⟩

theorem a24682 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0617.g24682 ⟨a24681, a24677, a24674, trivial⟩

theorem a24683 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0617.g24683 ⟨trivial, trivial, trivial, trivial⟩

theorem a24684 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0617.g24684 ⟨trivial, trivial, a24683, trivial⟩

theorem a24685 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0617.g24685 ⟨trivial, trivial, trivial, trivial⟩

theorem a24686 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0617.g24686 ⟨trivial, a24685, trivial⟩

theorem a24687 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0617.g24687 ⟨trivial, a24686, a24684, trivial, trivial⟩

theorem a24688 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0617.g24688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24689 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0617.g24689 ⟨a24688, trivial, trivial, trivial, trivial⟩

theorem a24690 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0617.g24690 ⟨trivial, trivial, trivial, trivial⟩

theorem a24691 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0617.g24691 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24692 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0617.g24692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24693 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block0617.g24693 ⟨a24692, trivial, trivial, trivial, trivial, trivial, a24691, trivial⟩

theorem a24694 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0617.g24694 ⟨a24693, a24690, a24689, trivial⟩

theorem a24695 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0617.g24695 ⟨trivial, a24694, trivial⟩

theorem a24696 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0617.g24696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24697 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0617.g24697 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24698 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0617.g24698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24699 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0617.g24699 ⟨a24698, a24697, a24696, trivial⟩

theorem a24700 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0617.g24700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24701 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0617.g24701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24702 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0617.g24702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24703 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0617.g24703 ⟨trivial, a24702, trivial⟩

theorem a24704 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0617.g24704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24705 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0617.g24705 ⟨a24704, a24703, trivial, a24701, trivial⟩

theorem a24706 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0617.g24706 ⟨trivial, a24705, trivial⟩

theorem a24707 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0617.g24707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24708 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block0617.g24708 ⟨a24707, a24706, trivial, a24700, trivial, trivial, a24699, trivial⟩

theorem a24709 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0617.g24709 ⟨a24708, a24695, a24687, trivial, trivial⟩

theorem a24710 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0617.g24710 ⟨trivial, trivial, trivial, trivial⟩

theorem a24711 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0617.g24711 ⟨a24710, trivial⟩

theorem a24712 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0617.g24712 ⟨trivial, a24711, trivial⟩

theorem a24713 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0617.g24713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24714 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0617.g24714 ⟨a24713, a24712, trivial, trivial⟩

theorem a24715 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0617.g24715 ⟨trivial, trivial, a24714, trivial⟩

theorem a24716 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0617.g24716 ⟨trivial, trivial, trivial, trivial⟩

theorem a24717 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0617.g24717 ⟨trivial, a24716, trivial⟩

theorem a24718 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0617.g24718 ⟨trivial, a24717, trivial, trivial⟩

theorem a24719 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0617.g24719 ⟨trivial, trivial, trivial, trivial⟩

theorem a24720 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0618.g24720 ⟨trivial, a24719, trivial⟩

theorem a24721 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0618.g24721 ⟨trivial, a24720, a24718, trivial⟩

theorem a24722 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0618.g24722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24723 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0618.g24723 ⟨a24722, trivial, trivial, trivial, trivial⟩

theorem a24724 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0618.g24724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24725 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0618.g24725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24724, trivial⟩

theorem a24726 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0618.g24726 ⟨a24725, trivial, a24723, trivial⟩

theorem a24727 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0618.g24727 ⟨trivial, a24726, trivial⟩

theorem a24728 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0618.g24728 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24729 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0618.g24729 ⟨trivial, trivial, trivial, trivial⟩

theorem a24730 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0618.g24730 ⟨trivial, trivial, a24729, trivial⟩

theorem a24731 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0618.g24731 ⟨trivial, trivial, trivial, trivial⟩

theorem a24732 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0618.g24732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24733 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0618.g24733 ⟨trivial, a24732, trivial⟩

theorem a24734 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0618.g24734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24735 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0618.g24735 ⟨a24734, a24733, a24731, a24730, trivial, trivial, trivial, a24728, trivial⟩

theorem a24736 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0618.g24736 ⟨a24735, a24727, a24721, trivial, trivial⟩

theorem a24737 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0618.g24737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24738 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0618.g24738 ⟨trivial, a24737, trivial⟩

theorem a24739 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0618.g24739 ⟨a24738, a24736, trivial⟩

theorem a24740 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0618.g24740 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24741 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0618.g24741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24742 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0618.g24742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24743 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0618.g24743 ⟨a24742, trivial, trivial, trivial⟩

theorem a24744 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0618.g24744 ⟨trivial, a24743, trivial⟩

theorem a24745 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0618.g24745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24746 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0618.g24746 ⟨a24745, a24744, a24741, a24740, trivial, trivial⟩

theorem a24747 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0618.g24747 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24748 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0618.g24748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24749 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0618.g24749 ⟨a24748, trivial, trivial, trivial, trivial⟩

theorem a24750 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0618.g24750 ⟨trivial, a24749, trivial⟩

theorem a24751 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0618.g24751 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24752 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0618.g24752 ⟨a24751, a24750, trivial, trivial, trivial, trivial⟩

theorem a24753 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0618.g24753 ⟨trivial, a24752, trivial⟩

theorem a24754 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0618.g24754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24755 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block0618.g24755 ⟨a24754, a24753, trivial, a24747, trivial, trivial, a24746, trivial⟩

theorem a24756 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0618.g24756 ⟨a24755, a24739, a24715, a24709, trivial⟩

theorem a24757 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0618.g24757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24758 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0618.g24758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24759 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0618.g24759 ⟨trivial, a24758, trivial⟩

theorem a24760 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0619.g24760 ⟨trivial, a24759, trivial, a24757, trivial⟩

theorem a24761 : GoodAt (mkPar 10 4) tab10 [1, 5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0619.g24761 ⟨trivial, a24760, trivial⟩

theorem a24762 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0619.g24762 ⟨a24761, a24756, trivial⟩

theorem a24763 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0619.g24763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24764 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0619.g24764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24765 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0619.g24765 ⟨trivial, trivial, a24764, trivial⟩

theorem a24766 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0619.g24766 ⟨trivial, a24765, trivial⟩

theorem a24767 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0619.g24767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24768 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0619.g24768 ⟨a24767, a24766, a24763, trivial, trivial⟩

theorem a24769 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0619.g24769 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24770 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0619.g24770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24771 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0619.g24771 ⟨trivial, trivial, trivial, trivial⟩

theorem a24772 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0619.g24772 ⟨trivial, a24771, trivial⟩

theorem a24773 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0619.g24773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24774 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0619.g24774 ⟨a24773, a24772, a24770, trivial, trivial⟩

theorem a24775 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0619.g24775 ⟨trivial, a24774, trivial⟩

theorem a24776 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0619.g24776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24777 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 4 Block0619.g24777 ⟨a24776, a24775, trivial, a24769, a24768, trivial⟩

theorem a24778 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0619.g24778 ⟨trivial, trivial, trivial, trivial⟩

theorem a24779 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0619.g24779 ⟨trivial, trivial, a24778, trivial⟩

theorem a24780 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0619.g24780 ⟨trivial, trivial, trivial, trivial⟩

theorem a24781 : GoodAt (mkPar 10 4) tab10 [2, 4, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0619.g24781 ⟨trivial, a24780, trivial⟩

theorem a24782 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0619.g24782 ⟨trivial, a24781, a24779, trivial, trivial⟩

theorem a24783 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0619.g24783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24784 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0619.g24784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24785 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0619.g24785 ⟨trivial, a24784, trivial⟩

theorem a24786 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0619.g24786 ⟨trivial, a24785, trivial, a24783, trivial⟩

theorem a24787 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0619.g24787 ⟨trivial, trivial, a24786, trivial⟩

theorem a24788 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0619.g24788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24789 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0619.g24789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24790 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0619.g24790 ⟨a24789, trivial, a24788, trivial⟩

theorem a24791 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0619.g24791 ⟨trivial, a24790, trivial⟩

theorem a24792 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0619.g24792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24793 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0619.g24793 ⟨a24792, a24791, trivial, trivial, trivial, trivial⟩

theorem a24794 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0619.g24794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24795 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0619.g24795 ⟨trivial, trivial, a24794, trivial⟩

theorem a24796 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0619.g24796 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24797 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0619.g24797 ⟨trivial, trivial, trivial, trivial⟩

theorem a24798 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0619.g24798 ⟨trivial, a24797, trivial⟩

theorem a24799 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0619.g24799 ⟨trivial, a24798, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
