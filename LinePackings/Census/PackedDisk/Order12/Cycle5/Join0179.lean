module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0716
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0717
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0718
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0719
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0178

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a28640 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0716.g28640 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28641 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0716.g28641 ⟨trivial, a28640, trivial⟩

theorem a28642 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0716.g28642 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28643 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0716.g28643 ⟨a28642, a28641, trivial, a28639, trivial⟩

theorem a28644 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0716.g28644 ⟨trivial, trivial, trivial, trivial⟩

theorem a28645 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0716.g28645 ⟨trivial, a28644, trivial⟩

theorem a28646 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0716.g28646 ⟨trivial, a28645, trivial⟩

theorem a28647 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0716.g28647 ⟨trivial, a28646, trivial⟩

theorem a28648 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0716.g28648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28649 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0716.g28649 ⟨trivial, trivial, a28648, trivial⟩

theorem a28650 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0716.g28650 ⟨trivial, a28649, trivial⟩

theorem a28651 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0716.g28651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28652 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0716.g28652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a28651, trivial⟩

theorem a28653 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 94 Block0716.g28653 ⟨a28652, a28650, trivial, a28647, trivial, trivial, trivial, trivial, a28643, trivial⟩

theorem a28654 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0716.g28654 ⟨a28653, a28633, a28627, a28620, trivial, trivial, a28617, trivial⟩

theorem a28655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0716.g28655 ⟨a28654, trivial, trivial⟩

theorem a28656 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0716.g28656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28657 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0716.g28657 ⟨a28656, trivial, trivial⟩

theorem a28658 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0716.g28658 ⟨trivial, a28657, trivial⟩

theorem a28659 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0716.g28659 ⟨a28658, a28655, trivial⟩

theorem a28660 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0716.g28660 ⟨trivial, trivial, trivial, trivial⟩

theorem a28661 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0716.g28661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28662 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 126 Block0716.g28662 ⟨a28661, trivial, trivial, trivial, trivial, trivial, trivial, a28660, trivial⟩

theorem a28663 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0716.g28663 ⟨a28662, trivial, trivial, trivial⟩

theorem a28664 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0716.g28664 ⟨trivial, trivial, trivial⟩

theorem a28665 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0716.g28665 ⟨trivial, trivial, trivial, trivial, trivial, a28664, trivial⟩

theorem a28666 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0716.g28666 ⟨a28665, trivial, trivial, trivial⟩

theorem a28667 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0716.g28667 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28668 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0716.g28668 ⟨trivial, trivial, trivial, trivial, trivial, a28667, trivial⟩

theorem a28669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0716.g28669 ⟨a28668, a28666, trivial⟩

theorem a28670 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0716.g28670 ⟨trivial, a28669, trivial⟩

theorem a28671 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0716.g28671 ⟨trivial, trivial, trivial, trivial⟩

theorem a28672 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0716.g28672 ⟨trivial, trivial, a28671, trivial⟩

theorem a28673 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0716.g28673 ⟨trivial, trivial, trivial, trivial⟩

theorem a28674 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0716.g28674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28675 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0716.g28675 ⟨trivial, trivial, a28674, trivial⟩

theorem a28676 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0716.g28676 ⟨trivial, a28675, trivial⟩

theorem a28677 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0716.g28677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28678 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0716.g28678 ⟨a28677, a28676, trivial, a28673, trivial, trivial, trivial, a28672, trivial⟩

theorem a28679 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0716.g28679 ⟨a28678, a28670, trivial, trivial⟩

theorem a28680 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28680 ⟨trivial, a28679, trivial⟩

theorem a28681 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0717.g28681 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28682 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0717.g28682 ⟨trivial, trivial, trivial, trivial⟩

theorem a28683 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28683 ⟨trivial, a28682, trivial⟩

theorem a28684 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0717.g28684 ⟨trivial, a28683, trivial, trivial, trivial⟩

theorem a28685 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28685 ⟨trivial, a28684, trivial⟩

theorem a28686 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0717.g28686 ⟨trivial, a28685, trivial, trivial, trivial, trivial, trivial, trivial, a28681, trivial⟩

theorem a28687 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0717.g28687 ⟨a28686, a28680, trivial, trivial, trivial, trivial, a28663, trivial⟩

theorem a28688 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0717.g28688 ⟨a28687, a28659, trivial, trivial⟩

theorem a28689 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0717.g28689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0717.g28690 ⟨a28689, trivial, trivial⟩

theorem a28691 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28691 ⟨trivial, a28690, trivial⟩

theorem a28692 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0717.g28692 ⟨trivial, a28691, trivial, trivial⟩

theorem a28693 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28693 ⟨trivial, a28692, trivial⟩

theorem a28694 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0717.g28694 ⟨a28693, a28688, trivial⟩

theorem a28695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0717.g28695 ⟨trivial, trivial, trivial, trivial⟩

theorem a28696 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0717.g28696 ⟨trivial, trivial, trivial, trivial⟩

theorem a28697 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0717.g28697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28698 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0717.g28698 ⟨a28697, trivial, a28696, trivial, trivial, trivial, a28695, trivial⟩

theorem a28699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0717.g28699 ⟨a28698, trivial, trivial⟩

theorem a28700 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28700 ⟨trivial, a28699, trivial⟩

theorem a28701 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0717.g28701 ⟨trivial, trivial, trivial, trivial⟩

theorem a28702 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28702 ⟨trivial, a28701, trivial⟩

theorem a28703 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0717.g28703 ⟨trivial, a28702, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28704 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0717.g28704 ⟨a28703, a28700, trivial, trivial⟩

theorem a28705 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0717.g28705 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28706 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0717.g28706 ⟨trivial, trivial, trivial, trivial⟩

theorem a28707 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0717.g28707 ⟨a28706, trivial, a28705, trivial⟩

theorem a28708 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0717.g28708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28709 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0717.g28709 ⟨a28708, trivial, trivial⟩

theorem a28710 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0717.g28710 ⟨trivial, trivial, a28709, trivial⟩

theorem a28711 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0717.g28711 ⟨trivial, trivial, trivial, trivial⟩

theorem a28712 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0717.g28712 ⟨trivial, trivial, a28711, trivial⟩

theorem a28713 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0717.g28713 ⟨trivial, trivial, trivial, trivial⟩

theorem a28714 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0717.g28714 ⟨trivial, trivial, trivial⟩

theorem a28715 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28715 ⟨trivial, a28714, trivial⟩

theorem a28716 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0717.g28716 ⟨trivial, a28715, trivial, trivial⟩

theorem a28717 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0717.g28717 ⟨trivial, trivial, trivial, trivial⟩

theorem a28718 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0717.g28718 ⟨trivial, a28717, trivial⟩

theorem a28719 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0717.g28719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28720 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0718.g28720 ⟨a28719, a28718, a28716, a28713, trivial, trivial, trivial, a28712, trivial⟩

theorem a28721 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0718.g28721 ⟨a28720, trivial, trivial, trivial⟩

theorem a28722 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28722 ⟨trivial, a28721, trivial⟩

theorem a28723 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0718.g28723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28724 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0718.g28724 ⟨trivial, trivial, trivial, trivial⟩

theorem a28725 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28725 ⟨trivial, a28724, trivial⟩

theorem a28726 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0718.g28726 ⟨trivial, a28725, trivial, trivial, trivial⟩

theorem a28727 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28727 ⟨trivial, a28726, trivial⟩

theorem a28728 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0718.g28728 ⟨trivial, a28727, trivial, trivial, trivial, trivial, trivial, a28723, trivial⟩

theorem a28729 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0718.g28729 ⟨a28728, a28722, a28710, trivial, trivial⟩

theorem a28730 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28730 ⟨trivial, a28729, trivial⟩

theorem a28731 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0718.g28731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28732 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0718.g28732 ⟨trivial, trivial, trivial, trivial⟩

theorem a28733 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0718.g28733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28734 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28734 ⟨trivial, a28733, trivial⟩

theorem a28735 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0718.g28735 ⟨trivial, a28734, trivial, trivial, trivial, trivial⟩

theorem a28736 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28736 ⟨trivial, a28735, trivial⟩

theorem a28737 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 86 Block0718.g28737 ⟨trivial, a28736, trivial, a28732, trivial, trivial, a28731, trivial⟩

theorem a28738 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0718.g28738 ⟨a28737, a28730, a28707, trivial, trivial, a28704, trivial⟩

theorem a28739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0718.g28739 ⟨a28738, a28694, trivial, trivial, a28599, trivial⟩

theorem a28740 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0718.g28740 ⟨a28739, a28549, trivial⟩

theorem a28741 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0718.g28741 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28742 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0718.g28742 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28743 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28743 ⟨trivial, a28742, trivial⟩

theorem a28744 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0718.g28744 ⟨trivial, a28743, trivial, trivial, trivial, a28741, trivial⟩

theorem a28745 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0718.g28745 ⟨a28744, trivial, trivial⟩

theorem a28746 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28746 ⟨trivial, a28745, trivial⟩

theorem a28747 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0718.g28747 ⟨trivial, trivial, trivial, trivial⟩

theorem a28748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28748 ⟨trivial, a28747, trivial⟩

theorem a28749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0718.g28749 ⟨trivial, trivial, trivial, trivial, a28748, trivial⟩

theorem a28750 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0718.g28750 ⟨a28749, a28746, trivial⟩

theorem a28751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0718.g28751 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28752 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28752 ⟨trivial, a28751, trivial⟩

theorem a28753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0718.g28753 ⟨trivial, a28752, trivial, trivial⟩

theorem a28754 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28754 ⟨trivial, a28753, trivial⟩

theorem a28755 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0718.g28755 ⟨trivial, trivial, trivial, trivial⟩

theorem a28756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28756 ⟨trivial, a28755, trivial⟩

theorem a28757 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0718.g28757 ⟨trivial, a28756, trivial⟩

theorem a28758 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0718.g28758 ⟨trivial, a28757, a28754, trivial⟩

theorem a28759 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0718.g28759 ⟨trivial, trivial, trivial⟩

theorem a28760 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0719.g28760 ⟨trivial, trivial, trivial⟩

theorem a28761 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0719.g28761 ⟨trivial, trivial, a28760, trivial⟩

theorem a28762 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0719.g28762 ⟨trivial, a28761, trivial⟩

theorem a28763 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0719.g28763 ⟨trivial, trivial, trivial, trivial⟩

theorem a28764 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0719.g28764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a28763, trivial⟩

theorem a28765 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0719.g28765 ⟨a28764, a28762, trivial, a28759, trivial, trivial, a28758, trivial⟩

theorem a28766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0719.g28766 ⟨a28765, trivial, a28750, trivial⟩

theorem a28767 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0719.g28767 ⟨trivial, trivial, trivial, trivial⟩

theorem a28768 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0719.g28768 ⟨trivial, a28767, trivial⟩

theorem a28769 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0719.g28769 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28770 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0719.g28770 ⟨a28769, a28768, trivial, trivial⟩

theorem a28771 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0719.g28771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28772 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0719.g28772 ⟨a28771, a28770, trivial⟩

theorem a28773 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0719.g28773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0719.g28774 ⟨a28773, trivial, trivial⟩

theorem a28775 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0719.g28775 ⟨trivial, a28774, trivial⟩

theorem a28776 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0719.g28776 ⟨trivial, a28775, trivial, trivial⟩

theorem a28777 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0719.g28777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28778 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0719.g28778 ⟨a28777, trivial, trivial⟩

theorem a28779 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0719.g28779 ⟨trivial, a28778, trivial⟩

theorem a28780 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0719.g28780 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28781 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0719.g28781 ⟨a28780, a28779, a28776, trivial⟩

theorem a28782 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0719.g28782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28783 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0719.g28783 ⟨a28782, trivial, trivial, trivial, trivial⟩

theorem a28784 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0719.g28784 ⟨trivial, a28783, trivial⟩

theorem a28785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0719.g28785 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28786 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0719.g28786 ⟨trivial, trivial, trivial, trivial, trivial, a28785, trivial⟩

theorem a28787 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0719.g28787 ⟨a28786, a28784, trivial, trivial⟩

theorem a28788 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0719.g28788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28789 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0719.g28789 ⟨a28788, a28787, trivial⟩

theorem a28790 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0719.g28790 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28791 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0719.g28791 ⟨a28790, a28789, trivial⟩

theorem a28792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0719.g28792 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28793 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0719.g28793 ⟨trivial, a28792, trivial⟩

theorem a28794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0719.g28794 ⟨trivial, trivial, a28793, trivial⟩

theorem a28795 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0719.g28795 ⟨trivial, trivial, trivial, trivial⟩

theorem a28796 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0719.g28796 ⟨trivial, trivial, trivial, trivial⟩

theorem a28797 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0719.g28797 ⟨trivial, a28796, trivial⟩

theorem a28798 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0719.g28798 ⟨trivial, a28797, trivial⟩

theorem a28799 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0719.g28799 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
