module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0716
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0717
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0718
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0719
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0178

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a28640 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0716.g28640 ⟨trivial, trivial, trivial⟩

theorem a28641 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0716.g28641 ⟨trivial, a28640, trivial, trivial⟩

theorem a28642 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0716.g28642 ⟨a28641, trivial⟩

theorem a28643 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0716.g28643 ⟨trivial, a28642, a28639, trivial, trivial⟩

theorem a28644 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0716.g28644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28645 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0716.g28645 ⟨a28644, trivial, trivial, trivial⟩

theorem a28646 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0716.g28646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28647 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0716.g28647 ⟨a28646, trivial, trivial⟩

theorem a28648 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0716.g28648 ⟨trivial, a28647, trivial⟩

theorem a28649 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0716.g28649 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28650 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0716.g28650 ⟨a28649, a28648, a28645, trivial⟩

theorem a28651 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0716.g28651 ⟨trivial, trivial, a28650, trivial⟩

theorem a28652 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0716.g28652 ⟨trivial, trivial, trivial, trivial⟩

theorem a28653 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0716.g28653 ⟨trivial, trivial, trivial, a28652, trivial⟩

theorem a28654 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0716.g28654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28655 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0716.g28655 ⟨trivial, a28654, trivial⟩

theorem a28656 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0716.g28656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28657 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0716.g28657 ⟨a28656, a28655, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28658 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0716.g28658 ⟨a28657, trivial, a28653, trivial, trivial⟩

theorem a28659 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0716.g28659 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28660 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0716.g28660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28661 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0716.g28661 ⟨trivial, a28660, trivial⟩

theorem a28662 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0716.g28662 ⟨trivial, a28661, trivial⟩

theorem a28663 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0716.g28663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28664 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0716.g28664 ⟨trivial, a28663, trivial⟩

theorem a28665 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0716.g28665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28666 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 30 Block0716.g28666 ⟨a28665, a28664, a28662, trivial, trivial, trivial, trivial, a28659, trivial⟩

theorem a28667 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0716.g28667 ⟨a28666, trivial, trivial, trivial⟩

theorem a28668 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0716.g28668 ⟨trivial, a28667, trivial⟩

theorem a28669 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0716.g28669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28670 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0716.g28670 ⟨a28669, trivial, trivial, trivial, trivial⟩

theorem a28671 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0716.g28671 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28672 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0716.g28672 ⟨trivial, a28671, trivial⟩

theorem a28673 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0716.g28673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28674 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0716.g28674 ⟨a28673, a28672, trivial, trivial, trivial, trivial⟩

theorem a28675 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0716.g28675 ⟨trivial, a28674, trivial⟩

theorem a28676 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0716.g28676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28677 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0716.g28677 ⟨a28676, a28675, trivial, trivial, trivial, trivial, a28670, trivial⟩

theorem a28678 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0716.g28678 ⟨a28677, a28668, a28658, trivial⟩

theorem a28679 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0716.g28679 ⟨trivial, trivial, trivial, trivial⟩

theorem a28680 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0717.g28680 ⟨a28679, trivial⟩

theorem a28681 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0717.g28681 ⟨a28680, a28678, trivial⟩

theorem a28682 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0717.g28682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28683 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0717.g28683 ⟨a28682, trivial, trivial, trivial, trivial⟩

theorem a28684 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0717.g28684 ⟨trivial, trivial, a28683, trivial⟩

theorem a28685 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0717.g28685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28686 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28686 ⟨trivial, a28685, trivial⟩

theorem a28687 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0717.g28687 ⟨trivial, a28686, trivial, trivial, trivial⟩

theorem a28688 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0717.g28688 ⟨a28687, trivial⟩

theorem a28689 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0717.g28689 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28690 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0717.g28690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28691 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28691 ⟨trivial, a28690, trivial⟩

theorem a28692 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0717.g28692 ⟨trivial, a28691, trivial, trivial⟩

theorem a28693 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0717.g28693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28694 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0717.g28694 ⟨a28693, a28692, trivial, trivial, trivial, trivial⟩

theorem a28695 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28695 ⟨trivial, a28694, trivial⟩

theorem a28696 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0717.g28696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28697 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0717.g28697 ⟨a28696, a28695, trivial, a28689, trivial⟩

theorem a28698 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0717.g28698 ⟨a28697, trivial⟩

theorem a28699 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 18 Block0717.g28699 ⟨trivial, a28698, a28688, trivial, a28684, trivial⟩

theorem a28700 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0717.g28700 ⟨a28699, a28681, a28651, a28643, a28637, trivial⟩

theorem a28701 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0717.g28701 ⟨a28700, a28629, a28563, trivial⟩

theorem a28702 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0717.g28702 ⟨a28701, trivial⟩

theorem a28703 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0717.g28703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28704 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0717.g28704 ⟨a28703, trivial, trivial⟩

theorem a28705 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28705 ⟨trivial, a28704, trivial⟩

theorem a28706 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28706 ⟨trivial, a28705, trivial⟩

theorem a28707 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0717.g28707 ⟨a28706, trivial⟩

theorem a28708 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0717.g28708 ⟨trivial, trivial, trivial⟩

theorem a28709 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28709 ⟨trivial, a28708, trivial⟩

theorem a28710 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0717.g28710 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28711 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0717.g28711 ⟨a28710, trivial, trivial⟩

theorem a28712 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28712 ⟨trivial, a28711, trivial⟩

theorem a28713 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28713 ⟨trivial, a28712, trivial⟩

theorem a28714 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0717.g28714 ⟨trivial, a28713, a28709, trivial⟩

theorem a28715 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0717.g28715 ⟨a28714, a28707, trivial⟩

theorem a28716 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0717.g28716 ⟨trivial, trivial, trivial⟩

theorem a28717 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28717 ⟨trivial, a28716, trivial⟩

theorem a28718 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0717.g28718 ⟨trivial, trivial, trivial⟩

theorem a28719 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0717.g28719 ⟨trivial, a28718, trivial⟩

theorem a28720 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0718.g28720 ⟨trivial, trivial, a28719, trivial⟩

theorem a28721 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0718.g28721 ⟨trivial, trivial, trivial, trivial⟩

theorem a28722 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0718.g28722 ⟨a28721, trivial, trivial⟩

theorem a28723 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28723 ⟨trivial, a28722, trivial⟩

theorem a28724 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28724 ⟨trivial, a28723, trivial⟩

theorem a28725 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0718.g28725 ⟨trivial, a28724, a28720, a28717, trivial⟩

theorem a28726 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0718.g28726 ⟨trivial, trivial, trivial, trivial⟩

theorem a28727 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28727 ⟨trivial, a28726, trivial⟩

theorem a28728 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0718.g28728 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28729 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28729 ⟨trivial, a28728, trivial⟩

theorem a28730 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0718.g28730 ⟨trivial, a28729, trivial, trivial, trivial, trivial⟩

theorem a28731 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0718.g28731 ⟨a28730, a28727, trivial, trivial, trivial⟩

theorem a28732 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0718.g28732 ⟨a28731, trivial⟩

theorem a28733 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0718.g28733 ⟨trivial, trivial, trivial, trivial⟩

theorem a28734 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28734 ⟨trivial, a28733, trivial⟩

theorem a28735 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0718.g28735 ⟨trivial, a28734, trivial, trivial⟩

theorem a28736 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28736 ⟨trivial, a28735, trivial⟩

theorem a28737 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0718.g28737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28738 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0718.g28738 ⟨a28737, a28736, trivial, trivial⟩

theorem a28739 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0718.g28739 ⟨a28738, a28732, trivial⟩

theorem a28740 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0718.g28740 ⟨trivial, trivial, trivial⟩

theorem a28741 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0718.g28741 ⟨trivial, trivial, trivial, trivial⟩

theorem a28742 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28742 ⟨trivial, a28741, trivial⟩

theorem a28743 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0718.g28743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28744 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0718.g28744 ⟨a28743, a28742, trivial, a28740, trivial⟩

theorem a28745 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0718.g28745 ⟨a28744, a28739, trivial⟩

theorem a28746 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0718.g28746 ⟨trivial, trivial, trivial, trivial⟩

theorem a28747 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28747 ⟨trivial, a28746, trivial⟩

theorem a28748 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0718.g28748 ⟨a28747, trivial⟩

theorem a28749 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0718.g28749 ⟨trivial, trivial, trivial, trivial⟩

theorem a28750 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0718.g28750 ⟨trivial, trivial, trivial, trivial⟩

theorem a28751 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28751 ⟨trivial, a28750, trivial⟩

theorem a28752 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0718.g28752 ⟨trivial, a28751, a28749, trivial⟩

theorem a28753 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0718.g28753 ⟨a28752, a28748, a28745, trivial⟩

theorem a28754 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0718.g28754 ⟨trivial, trivial, trivial⟩

theorem a28755 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0718.g28755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28756 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0718.g28756 ⟨a28755, trivial, trivial⟩

theorem a28757 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0718.g28757 ⟨trivial, a28756, trivial⟩

theorem a28758 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0718.g28758 ⟨trivial, a28757, a28754, trivial⟩

theorem a28759 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0718.g28759 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28760 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0719.g28760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28761 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0719.g28761 ⟨trivial, a28760, trivial⟩

theorem a28762 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0719.g28762 ⟨trivial, a28761, trivial, trivial, trivial⟩

theorem a28763 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0719.g28763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28764 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0719.g28764 ⟨a28763, trivial, trivial, trivial, trivial, trivial⟩

theorem a28765 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0719.g28765 ⟨trivial, trivial, trivial, a28764, trivial⟩

theorem a28766 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0719.g28766 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28767 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0719.g28767 ⟨trivial, trivial, a28766, trivial⟩

theorem a28768 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0719.g28768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28769 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0719.g28769 ⟨trivial, trivial, trivial, a28768, trivial⟩

theorem a28770 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0719.g28770 ⟨trivial, trivial, trivial, trivial, trivial, a28769, trivial⟩

theorem a28771 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0719.g28771 ⟨a28770, trivial, a28767, a28765, trivial⟩

theorem a28772 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0719.g28772 ⟨trivial, a28771, trivial⟩

theorem a28773 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0719.g28773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28774 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0719.g28774 ⟨trivial, trivial, trivial, a28773, trivial⟩

theorem a28775 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0719.g28775 ⟨trivial, trivial, trivial, a28774, trivial⟩

theorem a28776 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0719.g28776 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28777 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0719.g28777 ⟨trivial, a28776, trivial⟩

theorem a28778 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0719.g28778 ⟨trivial, a28777, trivial, trivial, trivial, trivial⟩

theorem a28779 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0719.g28779 ⟨trivial, a28778, trivial⟩

theorem a28780 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0719.g28780 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28781 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0719.g28781 ⟨a28780, a28779, trivial, trivial, trivial, a28775, trivial⟩

theorem a28782 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 4 Block0719.g28782 ⟨a28781, a28772, trivial, a28762, a28759, trivial⟩

theorem a28783 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0719.g28783 ⟨a28782, a28758, trivial⟩

theorem a28784 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0719.g28784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28785 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0719.g28785 ⟨trivial, trivial, a28784, trivial⟩

theorem a28786 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0719.g28786 ⟨trivial, trivial, trivial, trivial⟩

theorem a28787 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0719.g28787 ⟨trivial, a28786, trivial⟩

theorem a28788 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0719.g28788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28789 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0719.g28789 ⟨a28788, a28787, trivial, trivial⟩

theorem a28790 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0719.g28790 ⟨trivial, a28789, trivial⟩

theorem a28791 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0719.g28791 ⟨trivial, a28790, trivial, trivial, trivial⟩

theorem a28792 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0719.g28792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28793 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0719.g28793 ⟨trivial, trivial, trivial, a28792, trivial⟩

theorem a28794 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0719.g28794 ⟨trivial, trivial, trivial, trivial⟩

theorem a28795 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0719.g28795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28796 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0719.g28796 ⟨a28795, trivial, a28794, a28793, trivial⟩

theorem a28797 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0719.g28797 ⟨trivial, a28796, trivial⟩

theorem a28798 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0719.g28798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28799 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0719.g28799 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
