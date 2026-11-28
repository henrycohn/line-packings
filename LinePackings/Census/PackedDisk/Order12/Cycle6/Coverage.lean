module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0016
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0017
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0018
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Join0001
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Join0002
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Join0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6

theorem a640 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0016.g640 ⟨trivial, a639, trivial⟩

theorem a641 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0016.g641 ⟨trivial, trivial, trivial⟩

theorem a642 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0016.g642 ⟨trivial, a641, trivial⟩

theorem a643 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0016.g643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a644 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0016.g644 ⟨a643, a642, trivial, trivial⟩

theorem a645 : GoodAt (mkPar 12 6) tab12 [3, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0016.g645 ⟨trivial, trivial, trivial, trivial⟩

theorem a646 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0016.g646 ⟨trivial, trivial, trivial⟩

theorem a647 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0016.g647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a648 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0016.g648 ⟨a647, a646, trivial, trivial⟩

theorem a649 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0016.g649 ⟨trivial, a648, trivial⟩

theorem a650 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0016.g650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a651 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0016.g651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a652 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0016.g652 ⟨trivial, a651, trivial⟩

theorem a653 : GoodAt (mkPar 12 6) tab12 [7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block0016.g653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a654 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0016.g654 ⟨a653, a652, trivial, trivial, trivial, trivial, trivial, a650, trivial⟩

theorem a655 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0016.g655 ⟨a654, a649, a645, trivial, trivial, a644, trivial⟩

theorem a656 : GoodAt (mkPar 12 6) tab12 [0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0016.g656 ⟨a655, a640, a631, trivial⟩

theorem a657 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0016.g657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a658 : GoodAt (mkPar 12 6) tab12 [0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0016.g658 ⟨a657, trivial, trivial, trivial⟩

theorem a659 : GoodAt (mkPar 12 6) tab12 [1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0016.g659 ⟨trivial, a658, trivial⟩

theorem a660 : GoodAt (mkPar 12 6) tab12 [5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0016.g660 ⟨a659, a656, trivial⟩

theorem a661 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0016.g661 ⟨trivial, trivial, trivial, trivial⟩

theorem a662 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0016.g662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a663 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0016.g663 ⟨a662, trivial, trivial⟩

theorem a664 : GoodAt (mkPar 12 6) tab12 [2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0016.g664 ⟨trivial, a663, trivial⟩

theorem a665 : GoodAt (mkPar 12 6) tab12 [3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0016.g665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a666 : GoodAt (mkPar 12 6) tab12 [0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0016.g666 ⟨a665, a664, a661, trivial, trivial⟩

theorem a667 : GoodAt (mkPar 12 6) tab12 [1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0016.g667 ⟨trivial, trivial, trivial, trivial⟩

theorem a668 : GoodAt (mkPar 12 6) tab12 [1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0016.g668 ⟨trivial, trivial, a667, trivial, trivial⟩

theorem a669 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0016.g669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a670 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0016.g670 ⟨a669, trivial, trivial, trivial⟩

theorem a671 : GoodAt (mkPar 12 6) tab12 [2, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0016.g671 ⟨trivial, trivial, a670, trivial⟩

theorem a672 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0016.g672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a673 : GoodAt (mkPar 12 6) tab12 [0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0016.g673 ⟨a672, trivial, trivial⟩

theorem a674 : GoodAt (mkPar 12 6) tab12 [1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0016.g674 ⟨trivial, trivial, trivial⟩

theorem a675 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0016.g675 ⟨trivial, a674, trivial, trivial⟩

theorem a676 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0016.g676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a677 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0016.g677 ⟨a676, trivial, trivial⟩

theorem a678 : GoodAt (mkPar 12 6) tab12 [2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0016.g678 ⟨trivial, a677, trivial⟩

theorem a679 : GoodAt (mkPar 12 6) tab12 [3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0016.g679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a680 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0017.g680 ⟨a679, a678, a675, a673, trivial⟩

theorem a681 : GoodAt (mkPar 12 6) tab12 [3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g681 ⟨trivial, a680, trivial⟩

theorem a682 : GoodAt (mkPar 12 6) tab12 [0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0017.g682 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a683 : GoodAt (mkPar 12 6) tab12 [4, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0017.g683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a684 : GoodAt (mkPar 12 6) tab12 [5, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0017.g684 ⟨trivial, trivial, trivial, trivial⟩

theorem a685 : GoodAt (mkPar 12 6) tab12 [0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0017.g685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a686 : GoodAt (mkPar 12 6) tab12 [6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g686 ⟨trivial, a685, trivial⟩

theorem a687 : GoodAt (mkPar 12 6) tab12 [7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block0017.g687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a688 : GoodAt (mkPar 12 6) tab12 [4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0017.g688 ⟨a687, a686, a684, a683, trivial, trivial, trivial, a682, trivial⟩

theorem a689 : GoodAt (mkPar 12 6) tab12 [0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0017.g689 ⟨a688, a681, a671, a668, a666, trivial⟩

theorem a690 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0017.g690 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a691 : GoodAt (mkPar 12 6) tab12 [0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0017.g691 ⟨a690, trivial, trivial⟩

theorem a692 : GoodAt (mkPar 12 6) tab12 [0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0017.g692 ⟨a691, trivial⟩

theorem a693 : GoodAt (mkPar 12 6) tab12 [0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g693 ⟨trivial, a692, trivial⟩

theorem a694 : GoodAt (mkPar 12 6) tab12 [5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g694 ⟨trivial, a693, trivial⟩

theorem a695 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0017.g695 ⟨trivial, trivial, trivial⟩

theorem a696 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g696 ⟨trivial, a695, trivial⟩

theorem a697 : GoodAt (mkPar 12 6) tab12 [2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0017.g697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a698 : GoodAt (mkPar 12 6) tab12 [0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0017.g698 ⟨a697, a696, trivial, trivial⟩

theorem a699 : GoodAt (mkPar 12 6) tab12 [0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g699 ⟨trivial, a698, trivial⟩

theorem a700 : GoodAt (mkPar 12 6) tab12 [6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g700 ⟨trivial, a699, trivial⟩

theorem a701 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0017.g701 ⟨trivial, trivial, trivial⟩

theorem a702 : GoodAt (mkPar 12 6) tab12 [2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0017.g702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a703 : GoodAt (mkPar 12 6) tab12 [0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0017.g703 ⟨a702, a701, trivial, trivial⟩

theorem a704 : GoodAt (mkPar 12 6) tab12 [1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0017.g704 ⟨trivial, trivial, trivial, trivial⟩

theorem a705 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0017.g705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a706 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0017.g706 ⟨a705, trivial, trivial, trivial⟩

theorem a707 : GoodAt (mkPar 12 6) tab12 [2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g707 ⟨trivial, a706, trivial⟩

theorem a708 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0017.g708 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a709 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0017.g709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a710 : GoodAt (mkPar 12 6) tab12 [5, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g710 ⟨trivial, a709, trivial⟩

theorem a711 : GoodAt (mkPar 12 6) tab12 [6, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0017.g711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a712 : GoodAt (mkPar 12 6) tab12 [3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0017.g712 ⟨a711, a710, trivial, trivial, trivial, trivial, a708, trivial⟩

theorem a713 : GoodAt (mkPar 12 6) tab12 [0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0017.g713 ⟨a712, a707, a704, a703, trivial⟩

theorem a714 : GoodAt (mkPar 12 6) tab12 [0, 1, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0017.g714 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a715 : GoodAt (mkPar 12 6) tab12 [1, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0017.g715 ⟨trivial, a714, trivial⟩

theorem a716 : GoodAt (mkPar 12 6) tab12 [7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0017.g716 ⟨a715, a713, trivial⟩

theorem a717 : GoodAt (mkPar 12 6) tab12 [0, 0, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0017.g717 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a718 : GoodAt (mkPar 12 6) tab12 [2, 0, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0017.g718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a719 : GoodAt (mkPar 12 6) tab12 [3, 0, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0017.g719 ⟨trivial, trivial, trivial, trivial⟩

theorem a720 : GoodAt (mkPar 12 6) tab12 [0, 4, 0, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0018.g720 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a721 : GoodAt (mkPar 12 6) tab12 [4, 0, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0018.g721 ⟨trivial, a720, trivial⟩

theorem a722 : GoodAt (mkPar 12 6) tab12 [5, 0, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0018.g722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a723 : GoodAt (mkPar 12 6) tab12 [0, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0018.g723 ⟨a722, a721, a719, a718, trivial, a717, trivial⟩

theorem a724 : GoodAt (mkPar 12 6) tab12 [0, 0, 7, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0018.g724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a725 : GoodAt (mkPar 12 6) tab12 [0, 7, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0018.g725 ⟨a724, trivial⟩

theorem a726 : GoodAt (mkPar 12 6) tab12 [7, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0018.g726 ⟨trivial, a725, trivial⟩

theorem a727 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 8, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0018.g727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a728 : GoodAt (mkPar 12 6) tab12 [3, 0, 8, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0018.g728 ⟨trivial, a727, trivial⟩

theorem a729 : GoodAt (mkPar 12 6) tab12 [0, 8, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0018.g729 ⟨trivial, a728, trivial, trivial, trivial, trivial⟩

theorem a730 : GoodAt (mkPar 12 6) tab12 [8, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0018.g730 ⟨trivial, a729, trivial⟩

theorem a731 : GoodAt (mkPar 12 6) tab12 [0, 9, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0018.g731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a732 : GoodAt (mkPar 12 6) tab12 [0, 8, 9, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0018.g732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a733 : GoodAt (mkPar 12 6) tab12 [8, 9, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0018.g733 ⟨a732, trivial⟩

theorem a734 : GoodAt (mkPar 12 6) tab12 [9, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 10 766 Block0018.g734 ⟨trivial, a733, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a731, trivial⟩

theorem a735 : GoodAt (mkPar 12 6) tab12 [8, 6, 4, 1] :=
  good_split _ _ 300 _ 10 126 Block0018.g735 ⟨a734, a730, a726, trivial, trivial, trivial, trivial, trivial, trivial, a723, trivial⟩

theorem a736 : GoodAt (mkPar 12 6) tab12 [6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block0018.g736 ⟨a735, a716, a700, a694, trivial, trivial, trivial, trivial, a689, trivial⟩

theorem a737 : GoodAt (mkPar 12 6) tab12 [4, 1] :=
  good_split _ _ 300 _ 7 12 Block0018.g737 ⟨a736, a660, a626, trivial, trivial, a610, a608, trivial⟩

theorem a738 : GoodAt (mkPar 12 6) tab12 [1] :=
  good_split _ _ 300 _ 5 0 Block0018.g738 ⟨a737, a501, a421, a417, a414, trivial⟩

theorem a739 : GoodAt (mkPar 12 6) tab12 [] :=
  good_split _ _ 300 _ 2 0 Block0018.g739 ⟨a738, a175, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 12 6) tab12 (root (mkPar 12 6)) :=
  good_root _ _ a739

end LinePackings.Census.PackedDisk.Order12.Cycle6
