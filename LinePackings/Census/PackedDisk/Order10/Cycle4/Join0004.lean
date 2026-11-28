module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0016
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0017
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0018
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0019
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a640 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0016.g640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a641 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0016.g641 ⟨a640, a639, trivial, trivial, trivial, trivial, a637, trivial⟩

theorem a642 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 4 Block0016.g642 ⟨a641, trivial, a635, a630, trivial⟩

theorem a643 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0016.g643 ⟨trivial, trivial, trivial, trivial⟩

theorem a644 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0016.g644 ⟨trivial, trivial, a643, trivial⟩

theorem a645 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0016.g645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a646 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0016.g646 ⟨a645, trivial, trivial, trivial, trivial⟩

theorem a647 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0016.g647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a648 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0016.g648 ⟨a647, trivial, trivial, trivial, trivial⟩

theorem a649 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g649 ⟨trivial, a648, trivial⟩

theorem a650 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0016.g650 ⟨trivial, a649, a646, trivial⟩

theorem a651 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0016.g651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a652 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0016.g652 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a653 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0016.g653 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a654 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0016.g654 ⟨trivial, trivial, trivial, trivial, trivial, a653, trivial⟩

theorem a655 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0016.g655 ⟨a654, a652, a651, trivial⟩

theorem a656 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g656 ⟨trivial, a655, trivial⟩

theorem a657 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0016.g657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a658 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0016.g658 ⟨trivial, trivial, trivial, a657, trivial⟩

theorem a659 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0016.g659 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a660 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0016.g660 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a661 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g661 ⟨trivial, a660, trivial⟩

theorem a662 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0016.g662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a663 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 4 Block0016.g663 ⟨a662, a661, trivial, a659, a658, trivial⟩

theorem a664 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g664 ⟨trivial, trivial, trivial⟩

theorem a665 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0016.g665 ⟨trivial, a664, trivial, trivial⟩

theorem a666 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0016.g666 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a667 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g667 ⟨trivial, a666, trivial⟩

theorem a668 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0016.g668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a669 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0016.g669 ⟨trivial, trivial, trivial, trivial, trivial, a668, trivial⟩

theorem a670 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0016.g670 ⟨a669, a667, a665, trivial, trivial, trivial, a663, trivial⟩

theorem a671 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0016.g671 ⟨a670, a656, a650, a644, trivial, trivial, a642, trivial⟩

theorem a672 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0016.g672 ⟨a671, a624, a611, trivial, trivial⟩

theorem a673 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0016.g673 ⟨trivial, trivial, trivial, trivial⟩

theorem a674 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0016.g674 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a675 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0016.g675 ⟨a674, a673, trivial, trivial, trivial⟩

theorem a676 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g676 ⟨trivial, a675, trivial⟩

theorem a677 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0016.g677 ⟨a676, a672, trivial⟩

theorem a678 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0016.g678 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a679 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0016.g679 ⟨trivial, trivial, trivial, a678, trivial⟩

theorem a680 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0017.g680 ⟨trivial, trivial, trivial, trivial⟩

theorem a681 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g681 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a682 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0017.g682 ⟨trivial, trivial, a681, a680, trivial⟩

theorem a683 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0017.g683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a684 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0017.g684 ⟨trivial, trivial, a683, trivial⟩

theorem a685 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a686 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0017.g686 ⟨trivial, trivial, a685, a684, trivial⟩

theorem a687 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0017.g687 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a688 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a689 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0017.g689 ⟨trivial, trivial, a688, trivial⟩

theorem a690 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g690 ⟨trivial, a689, trivial⟩

theorem a691 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a692 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0017.g692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a691, trivial⟩

theorem a693 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0017.g693 ⟨a692, a690, trivial, a687, trivial, trivial, trivial, a686, trivial⟩

theorem a694 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0017.g694 ⟨a693, a682, a679, trivial, trivial⟩

theorem a695 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a696 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0017.g696 ⟨trivial, trivial, a695, trivial⟩

theorem a697 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g697 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a698 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g698 ⟨trivial, a697, trivial⟩

theorem a699 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0017.g699 ⟨trivial, a698, a696, trivial⟩

theorem a700 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g700 ⟨trivial, trivial, trivial⟩

theorem a701 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g701 ⟨trivial, a700, trivial⟩

theorem a702 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0017.g702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a703 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0017.g703 ⟨a702, a701, trivial, trivial, trivial⟩

theorem a704 : GoodAt (mkPar 10 4) tab10 [2, 3, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0017.g704 ⟨trivial, trivial, trivial, trivial⟩

theorem a705 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0017.g705 ⟨a704, trivial, a703, trivial⟩

theorem a706 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a707 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0017.g707 ⟨trivial, trivial, trivial, a706, trivial⟩

theorem a708 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0017.g708 ⟨trivial, trivial, trivial, trivial⟩

theorem a709 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0017.g709 ⟨trivial, trivial, a708, trivial, trivial⟩

theorem a710 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0017.g710 ⟨trivial, trivial, trivial, trivial⟩

theorem a711 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a712 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a713 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0017.g713 ⟨trivial, trivial, trivial, trivial, trivial, a712, trivial⟩

theorem a714 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0017.g714 ⟨a713, a711, a710, trivial⟩

theorem a715 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g715 ⟨trivial, a714, trivial⟩

theorem a716 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0017.g716 ⟨trivial, trivial, trivial, trivial⟩

theorem a717 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0017.g717 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a718 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0017.g718 ⟨trivial, trivial, a717, a716, trivial⟩

theorem a719 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a720 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g720 ⟨trivial, a719, trivial⟩

theorem a721 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0018.g721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a722 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0018.g722 ⟨a721, a720, trivial, trivial, trivial, trivial, trivial, a718, trivial⟩

theorem a723 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0018.g723 ⟨a722, a715, a709, a707, trivial, trivial⟩

theorem a724 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a725 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g725 ⟨trivial, a724, trivial⟩

theorem a726 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0018.g726 ⟨a725, a723, trivial⟩

theorem a727 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g727 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a728 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a729 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0018.g729 ⟨trivial, trivial, trivial, trivial⟩

theorem a730 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g730 ⟨trivial, a729, trivial⟩

theorem a731 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0018.g731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a732 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0018.g732 ⟨a731, a730, a728, a727, trivial, trivial⟩

theorem a733 : GoodAt (mkPar 10 4) tab10 [2, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0018.g733 ⟨trivial, trivial, trivial, trivial⟩

theorem a734 : GoodAt (mkPar 10 4) tab10 [3, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0018.g734 ⟨trivial, trivial, trivial, trivial⟩

theorem a735 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0018.g735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a736 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g736 ⟨trivial, a735, trivial⟩

theorem a737 : GoodAt (mkPar 10 4) tab10 [5, 0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0018.g737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a738 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0018.g738 ⟨a737, a736, trivial, trivial, trivial, trivial, trivial⟩

theorem a739 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g739 ⟨trivial, a738, trivial⟩

theorem a740 : GoodAt (mkPar 10 4) tab10 [5, 5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g740 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a741 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0018.g741 ⟨a740, a739, a734, a733, trivial, a732, trivial⟩

theorem a742 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0018.g742 ⟨a741, a726, a705, a699, trivial, a694, trivial⟩

theorem a743 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0018.g743 ⟨a742, a677, a604, trivial, trivial⟩

theorem a744 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g744 ⟨trivial, trivial, trivial⟩

theorem a745 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g745 ⟨trivial, a744, trivial⟩

theorem a746 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0018.g746 ⟨trivial, trivial, trivial, trivial⟩

theorem a747 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g747 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a748 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0018.g748 ⟨a747, trivial, trivial, trivial, a746, trivial⟩

theorem a749 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0018.g749 ⟨a748, trivial, trivial, trivial⟩

theorem a750 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g750 ⟨trivial, a749, trivial⟩

theorem a751 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g751 ⟨trivial, trivial, trivial⟩

theorem a752 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0018.g752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a753 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0018.g753 ⟨trivial, trivial, trivial, trivial⟩

theorem a754 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0018.g754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a753, trivial⟩

theorem a755 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 4 Block0018.g755 ⟨a754, trivial, a752, a751, trivial⟩

theorem a756 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0018.g756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a757 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g757 ⟨trivial, a756, trivial⟩

theorem a758 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g758 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a759 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0018.g759 ⟨trivial, trivial, trivial, trivial, trivial, a758, trivial⟩

theorem a760 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0019.g760 ⟨a759, a757, trivial, trivial, trivial, a755, trivial⟩

theorem a761 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0019.g761 ⟨a760, a750, a745, trivial, trivial⟩

theorem a762 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0019.g762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a763 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g763 ⟨trivial, a762, trivial⟩

theorem a764 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0019.g764 ⟨a763, a761, trivial⟩

theorem a765 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0019.g765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a766 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g766 ⟨trivial, a765, trivial⟩

theorem a767 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0019.g767 ⟨trivial, a766, trivial, trivial⟩

theorem a768 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0019.g768 ⟨a767, a764, trivial⟩

theorem a769 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g769 ⟨trivial, trivial, trivial, trivial⟩

theorem a770 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0019.g770 ⟨trivial, trivial, a769, trivial⟩

theorem a771 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0019.g771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a772 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0019.g772 ⟨a771, a770, trivial⟩

theorem a773 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g773 ⟨trivial, trivial, trivial, trivial⟩

theorem a774 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a775 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0019.g775 ⟨a774, trivial, trivial, trivial, a773, trivial⟩

theorem a776 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0019.g776 ⟨a775, trivial, trivial, trivial⟩

theorem a777 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g777 ⟨trivial, trivial, trivial, trivial⟩

theorem a778 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g778 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a779 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0019.g779 ⟨a778, trivial, trivial, trivial, a777, trivial⟩

theorem a780 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0019.g780 ⟨a779, trivial, trivial, trivial⟩

theorem a781 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g781 ⟨trivial, a780, trivial⟩

theorem a782 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g782 ⟨trivial, trivial, trivial, trivial⟩

theorem a783 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0019.g783 ⟨a782, a781, a776, trivial⟩

theorem a784 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g784 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a785 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0019.g785 ⟨trivial, trivial, trivial, a784, trivial⟩

theorem a786 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g786 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a787 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0019.g787 ⟨a786, a785, trivial⟩

theorem a788 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g788 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a789 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g789 ⟨trivial, a788, trivial⟩

theorem a790 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g790 ⟨trivial, a789, trivial⟩

theorem a791 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0019.g791 ⟨trivial, trivial, trivial, a790, trivial⟩

theorem a792 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0019.g792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a793 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0019.g793 ⟨trivial, trivial, a792, trivial⟩

theorem a794 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g794 ⟨trivial, trivial, trivial, trivial⟩

theorem a795 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g795 ⟨trivial, a794, trivial⟩

theorem a796 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0019.g796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a797 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0019.g797 ⟨a796, a795, trivial, trivial, trivial, trivial, a793, trivial⟩

theorem a798 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 4 Block0019.g798 ⟨a797, trivial, a791, a787, trivial⟩

theorem a799 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0019.g799 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
