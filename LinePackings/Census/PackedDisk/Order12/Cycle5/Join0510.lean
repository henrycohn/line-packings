module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2040
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2041
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2042
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2043
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0509

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a81600 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2040.g81600 ⟨trivial, trivial, trivial, a81599, trivial⟩

theorem a81601 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2040.g81601 ⟨trivial, a81600, trivial⟩

theorem a81602 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2040.g81602 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81603 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2040.g81603 ⟨trivial, trivial, trivial, trivial, trivial, a81602, trivial⟩

theorem a81604 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2040.g81604 ⟨a81603, a81601, a81598, trivial, trivial, trivial, a81595, trivial⟩

theorem a81605 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2040.g81605 ⟨a81604, a81590, a81583, trivial, trivial, trivial, a81578, trivial⟩

theorem a81606 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2040.g81606 ⟨a81605, a81559, a81550, trivial, trivial⟩

theorem a81607 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2040.g81607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81608 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2040.g81608 ⟨a81607, trivial, trivial, trivial, trivial⟩

theorem a81609 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2040.g81609 ⟨trivial, a81608, trivial⟩

theorem a81610 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2040.g81610 ⟨a81609, a81606, trivial⟩

theorem a81611 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2040.g81611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81612 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2040.g81612 ⟨a81611, trivial, trivial, trivial⟩

theorem a81613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2040.g81613 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81614 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2040.g81614 ⟨trivial, trivial, a81613, trivial⟩

theorem a81615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2040.g81615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81616 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2040.g81616 ⟨trivial, a81615, trivial⟩

theorem a81617 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2040.g81617 ⟨trivial, trivial, trivial, trivial, a81616, trivial⟩

theorem a81618 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2040.g81618 ⟨trivial, trivial, trivial, a81617, trivial⟩

theorem a81619 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2040.g81619 ⟨trivial, trivial, trivial, trivial⟩

theorem a81620 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2040.g81620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81621 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2040.g81621 ⟨trivial, trivial, trivial, trivial⟩

theorem a81622 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2040.g81622 ⟨trivial, trivial, trivial, trivial, a81621, trivial⟩

theorem a81623 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2040.g81623 ⟨trivial, trivial, a81622, trivial⟩

theorem a81624 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2040.g81624 ⟨trivial, a81623, trivial⟩

theorem a81625 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2040.g81625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81626 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2040.g81626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a81625, trivial⟩

theorem a81627 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2040.g81627 ⟨a81626, a81624, a81620, a81619, trivial, trivial, trivial, a81618, trivial⟩

theorem a81628 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2040.g81628 ⟨a81627, a81614, a81612, trivial, trivial⟩

theorem a81629 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2040.g81629 ⟨trivial, trivial, trivial⟩

theorem a81630 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2040.g81630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81631 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2040.g81631 ⟨a81630, trivial, trivial, trivial, trivial⟩

theorem a81632 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2040.g81632 ⟨trivial, trivial, trivial, trivial⟩

theorem a81633 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2040.g81633 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2040.g81634 ⟨trivial, a81633, trivial⟩

theorem a81635 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2040.g81635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81636 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2040.g81636 ⟨a81635, trivial, trivial, trivial, a81634, trivial⟩

theorem a81637 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2040.g81637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81638 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2040.g81638 ⟨trivial, trivial, trivial, trivial, trivial, a81637, trivial⟩

theorem a81639 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2040.g81639 ⟨a81638, trivial, a81636, trivial⟩

theorem a81640 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81640 ⟨trivial, a81639, trivial⟩

theorem a81641 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2041.g81641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81642 ⟨trivial, a81641, trivial⟩

theorem a81643 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2041.g81643 ⟨trivial, trivial, trivial, trivial, trivial, a81642, trivial⟩

theorem a81644 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2041.g81644 ⟨trivial, trivial, trivial, a81643, trivial⟩

theorem a81645 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2041.g81645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81646 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2041.g81646 ⟨trivial, trivial, trivial, a81645, trivial⟩

theorem a81647 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81647 ⟨trivial, a81646, trivial⟩

theorem a81648 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2041.g81648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81649 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2041.g81649 ⟨a81648, a81647, trivial, trivial, trivial, trivial, trivial, a81644, trivial⟩

theorem a81650 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2041.g81650 ⟨a81649, a81640, a81632, a81631, trivial, trivial⟩

theorem a81651 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2041.g81651 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81652 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81652 ⟨trivial, a81651, trivial⟩

theorem a81653 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2041.g81653 ⟨a81652, a81650, trivial⟩

theorem a81654 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2041.g81654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81655 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2041.g81655 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81656 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2041.g81656 ⟨trivial, trivial, a81655, trivial⟩

theorem a81657 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81657 ⟨trivial, a81656, trivial⟩

theorem a81658 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2041.g81658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81659 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2041.g81659 ⟨a81658, a81657, trivial, a81654, trivial, trivial⟩

theorem a81660 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2041.g81660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81661 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2041.g81661 ⟨trivial, trivial, trivial, a81660, trivial⟩

theorem a81662 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81662 ⟨trivial, a81661, trivial⟩

theorem a81663 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2041.g81663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81664 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2041.g81664 ⟨a81663, a81662, trivial, trivial, trivial, trivial, trivial⟩

theorem a81665 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81665 ⟨trivial, a81664, trivial⟩

theorem a81666 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2041.g81666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81667 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2041.g81667 ⟨a81666, a81665, trivial, trivial, trivial, trivial, trivial, a81659, trivial⟩

theorem a81668 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2041.g81668 ⟨a81667, a81653, a81629, trivial, trivial, trivial, a81628, trivial⟩

theorem a81669 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2041.g81669 ⟨a81668, a81610, trivial, trivial⟩

theorem a81670 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2041.g81670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81671 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2041.g81671 ⟨a81670, trivial, trivial, trivial, trivial⟩

theorem a81672 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81672 ⟨trivial, a81671, trivial⟩

theorem a81673 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2041.g81673 ⟨trivial, a81672, trivial, trivial⟩

theorem a81674 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2041.g81674 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81675 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2041.g81675 ⟨a81674, trivial, trivial, trivial⟩

theorem a81676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2041.g81676 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81677 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81677 ⟨trivial, a81676, trivial⟩

theorem a81678 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2041.g81678 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81679 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2041.g81679 ⟨trivial, a81678, trivial⟩

theorem a81680 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2042.g81680 ⟨trivial, trivial, trivial, trivial, a81679, trivial⟩

theorem a81681 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2042.g81681 ⟨trivial, trivial, trivial, a81680, trivial⟩

theorem a81682 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2042.g81682 ⟨trivial, trivial, trivial⟩

theorem a81683 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2042.g81683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81684 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2042.g81684 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81685 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2042.g81685 ⟨trivial, trivial, a81684, trivial⟩

theorem a81686 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2042.g81686 ⟨trivial, a81685, trivial⟩

theorem a81687 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2042.g81687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81688 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2042.g81688 ⟨a81687, a81686, a81683, a81682, trivial, trivial, trivial, a81681, trivial⟩

theorem a81689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2042.g81689 ⟨a81688, a81677, a81675, trivial, trivial⟩

theorem a81690 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2042.g81690 ⟨trivial, a81689, trivial⟩

theorem a81691 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2042.g81691 ⟨trivial, trivial, trivial⟩

theorem a81692 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2042.g81692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81693 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 11 Block2042.g81693 ⟨a81692, trivial, a81691, trivial, trivial, trivial⟩

theorem a81694 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2042.g81694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81695 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2042.g81695 ⟨trivial, a81694, trivial⟩

theorem a81696 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2042.g81696 ⟨trivial, a81695, trivial, trivial⟩

theorem a81697 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2042.g81697 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81698 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2042.g81698 ⟨trivial, trivial, a81697, trivial⟩

theorem a81699 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2042.g81699 ⟨trivial, a81698, trivial⟩

theorem a81700 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2042.g81700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81701 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2042.g81701 ⟨a81700, a81699, trivial, trivial, trivial, trivial⟩

theorem a81702 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2042.g81702 ⟨trivial, a81701, trivial⟩

theorem a81703 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2042.g81703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81704 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2042.g81704 ⟨a81703, a81702, trivial, a81696, trivial, trivial, trivial, trivial, a81693, trivial⟩

theorem a81705 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2042.g81705 ⟨a81704, a81690, a81673, trivial, trivial⟩

theorem a81706 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2042.g81706 ⟨trivial, trivial, trivial, trivial⟩

theorem a81707 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2042.g81707 ⟨trivial, trivial, trivial, trivial⟩

theorem a81708 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2042.g81708 ⟨trivial, a81707, trivial⟩

theorem a81709 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2042.g81709 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81710 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2042.g81710 ⟨trivial, trivial, trivial, a81709, trivial⟩

theorem a81711 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2042.g81711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81712 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2042.g81712 ⟨trivial, a81711, trivial⟩

theorem a81713 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2042.g81713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81714 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2042.g81714 ⟨a81713, a81712, trivial, trivial, trivial, trivial, trivial, a81710, trivial⟩

theorem a81715 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 9 Block2042.g81715 ⟨a81714, trivial, a81708, a81706, trivial, trivial⟩

theorem a81716 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2042.g81716 ⟨trivial, a81715, trivial⟩

theorem a81717 : GoodAt (mkPar 12 5) tab12 [5, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2042.g81717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81718 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2042.g81718 ⟨a81717, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81719 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2042.g81719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81720 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81720 ⟨trivial, a81719, trivial⟩

theorem a81721 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2043.g81721 ⟨trivial, a81720, trivial, trivial, trivial, trivial, trivial⟩

theorem a81722 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81722 ⟨trivial, a81721, trivial⟩

theorem a81723 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2043.g81723 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81724 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2043.g81724 ⟨a81723, a81722, trivial, trivial, trivial, trivial, trivial, a81718, trivial⟩

theorem a81725 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2043.g81725 ⟨a81724, a81716, trivial, trivial, trivial⟩

theorem a81726 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81726 ⟨trivial, a81725, trivial⟩

theorem a81727 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2043.g81727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81728 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2043.g81728 ⟨trivial, trivial, trivial, trivial⟩

theorem a81729 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2043.g81729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81730 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2043.g81730 ⟨a81729, trivial, trivial, trivial, trivial, trivial⟩

theorem a81731 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81731 ⟨trivial, a81730, trivial⟩

theorem a81732 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2043.g81732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81733 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2043.g81733 ⟨a81732, a81731, a81728, a81727, trivial, trivial⟩

theorem a81734 : GoodAt (mkPar 12 5) tab12 [5, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2043.g81734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81735 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2043.g81735 ⟨a81734, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81736 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81736 ⟨trivial, a81735, trivial⟩

theorem a81737 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2043.g81737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81738 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2043.g81738 ⟨a81737, a81736, trivial, trivial, trivial, trivial⟩

theorem a81739 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81739 ⟨trivial, a81738, trivial⟩

theorem a81740 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2043.g81740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81741 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2043.g81741 ⟨a81740, a81739, trivial, trivial, trivial, trivial, trivial, a81733, trivial⟩

theorem a81742 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2043.g81742 ⟨a81741, a81726, trivial, trivial, a81705, trivial⟩

theorem a81743 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2043.g81743 ⟨a81742, a81669, trivial⟩

theorem a81744 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2043.g81744 ⟨a81743, trivial⟩

theorem a81745 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2043.g81745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81746 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2043.g81746 ⟨a81745, trivial, trivial, trivial, trivial⟩

theorem a81747 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2043.g81747 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81748 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2043.g81748 ⟨trivial, trivial, trivial, trivial, trivial, a81747, trivial⟩

theorem a81749 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2043.g81749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81750 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2043.g81750 ⟨a81749, trivial, trivial, a81748, trivial⟩

theorem a81751 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81751 ⟨trivial, a81750, trivial⟩

theorem a81752 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81752 ⟨trivial, a81751, trivial⟩

theorem a81753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2043.g81753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81754 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2043.g81754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a81753, trivial⟩

theorem a81755 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2043.g81755 ⟨trivial, trivial, trivial, trivial, a81754, trivial⟩

theorem a81756 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2043.g81756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81757 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81757 ⟨trivial, a81756, trivial⟩

theorem a81758 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2043.g81758 ⟨trivial, a81757, trivial⟩

theorem a81759 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2043.g81759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
