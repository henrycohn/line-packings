module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0016
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0017
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0018
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0019
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a640 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g640 ⟨trivial, a639, trivial⟩

theorem a641 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g641 ⟨trivial, a640, trivial⟩

theorem a642 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0016.g642 ⟨trivial, a641, trivial, trivial⟩

theorem a643 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0016.g643 ⟨trivial, trivial, trivial, a642, trivial⟩

theorem a644 : GoodAt (mkPar 11 5) tab11 [1, 4, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g644 ⟨trivial, trivial, trivial⟩

theorem a645 : GoodAt (mkPar 11 5) tab11 [4, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0016.g645 ⟨trivial, a644, trivial, trivial⟩

theorem a646 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g646 ⟨trivial, trivial, trivial⟩

theorem a647 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g647 ⟨trivial, a646, trivial⟩

theorem a648 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g648 ⟨trivial, a647, trivial⟩

theorem a649 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0016.g649 ⟨trivial, a648, trivial, trivial⟩

theorem a650 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0016.g650 ⟨trivial, trivial, trivial, a649, trivial⟩

theorem a651 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g651 ⟨trivial, a650, trivial⟩

theorem a652 : GoodAt (mkPar 11 5) tab11 [0, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0016.g652 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a653 : GoodAt (mkPar 11 5) tab11 [0, 7, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0016.g653 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a654 : GoodAt (mkPar 11 5) tab11 [7, 7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g654 ⟨trivial, a653, trivial⟩

theorem a655 : GoodAt (mkPar 11 5) tab11 [7, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0016.g655 ⟨trivial, a654, trivial, trivial, trivial, trivial, trivial, trivial, a652, trivial⟩

theorem a656 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0016.g656 ⟨a655, a651, trivial, a645, trivial, trivial, trivial, a643, trivial⟩

theorem a657 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0016.g657 ⟨a656, a636, trivial, trivial, trivial, a627, trivial⟩

theorem a658 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0016.g658 ⟨a657, a620, a610, trivial⟩

theorem a659 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0016.g659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a660 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0016.g660 ⟨a659, trivial, trivial, trivial, trivial⟩

theorem a661 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0016.g661 ⟨a660, trivial, trivial⟩

theorem a662 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0016.g662 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a663 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0016.g663 ⟨a662, a661, trivial⟩

theorem a664 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0016.g664 ⟨trivial, trivial, trivial, trivial⟩

theorem a665 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g665 ⟨trivial, trivial, trivial⟩

theorem a666 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g666 ⟨trivial, a665, trivial⟩

theorem a667 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0016.g667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a668 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0016.g668 ⟨a667, a666, trivial, trivial, a664, trivial⟩

theorem a669 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0016.g669 ⟨a668, a663, trivial⟩

theorem a670 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g670 ⟨trivial, a669, trivial⟩

theorem a671 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g671 ⟨trivial, trivial, trivial⟩

theorem a672 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g672 ⟨trivial, trivial, trivial⟩

theorem a673 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0016.g673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a674 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0016.g674 ⟨a673, trivial, a672, trivial⟩

theorem a675 : GoodAt (mkPar 11 5) tab11 [3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g675 ⟨trivial, a674, trivial⟩

theorem a676 : GoodAt (mkPar 11 5) tab11 [0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0016.g676 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a677 : GoodAt (mkPar 11 5) tab11 [3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0016.g677 ⟨a676, trivial⟩

theorem a678 : GoodAt (mkPar 11 5) tab11 [4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0016.g678 ⟨trivial, a677, trivial, trivial, trivial, trivial⟩

theorem a679 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0016.g679 ⟨a678, a675, trivial, trivial, a671, trivial⟩

theorem a680 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0017.g680 ⟨a679, a670, trivial, trivial⟩

theorem a681 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0017.g681 ⟨a680, trivial, trivial⟩

theorem a682 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0017.g682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a683 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0017.g683 ⟨a682, trivial, trivial⟩

theorem a684 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a685 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g685 ⟨trivial, a684, trivial⟩

theorem a686 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0017.g686 ⟨trivial, a685, trivial, trivial, trivial, trivial⟩

theorem a687 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0017.g687 ⟨a686, trivial, trivial, a683, trivial⟩

theorem a688 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0017.g688 ⟨a687, a681, trivial⟩

theorem a689 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g689 ⟨trivial, trivial, trivial⟩

theorem a690 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g690 ⟨trivial, a689, trivial⟩

theorem a691 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g691 ⟨trivial, a690, trivial⟩

theorem a692 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g692 ⟨trivial, a691, trivial⟩

theorem a693 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g693 ⟨trivial, trivial, trivial⟩

theorem a694 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g694 ⟨trivial, a693, trivial⟩

theorem a695 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0017.g695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a696 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0017.g696 ⟨a695, a694, trivial, trivial, trivial, a692, trivial⟩

theorem a697 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0017.g697 ⟨a696, trivial, trivial⟩

theorem a698 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g698 ⟨trivial, trivial, trivial⟩

theorem a699 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0017.g699 ⟨trivial, trivial, trivial, trivial⟩

theorem a700 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0017.g700 ⟨trivial, trivial, trivial, trivial, trivial, a699, trivial⟩

theorem a701 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0017.g701 ⟨a700, a698, a697, trivial⟩

theorem a702 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g702 ⟨trivial, trivial, trivial⟩

theorem a703 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a704 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0017.g704 ⟨a703, a702, trivial⟩

theorem a705 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0017.g705 ⟨trivial, trivial, trivial, trivial⟩

theorem a706 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0017.g706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a707 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0017.g707 ⟨a706, trivial, trivial, trivial, a705, trivial⟩

theorem a708 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0017.g708 ⟨a707, a704, trivial⟩

theorem a709 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g709 ⟨trivial, a708, trivial⟩

theorem a710 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g710 ⟨trivial, trivial, trivial⟩

theorem a711 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0017.g711 ⟨trivial, trivial, trivial, trivial⟩

theorem a712 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g712 ⟨trivial, a711, trivial⟩

theorem a713 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0017.g713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a714 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0017.g714 ⟨a713, a712, trivial, trivial, trivial, a710, trivial⟩

theorem a715 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0017.g715 ⟨a714, a709, trivial, trivial⟩

theorem a716 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g716 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a717 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g717 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a718 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g718 ⟨trivial, a717, trivial⟩

theorem a719 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0017.g719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a720 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0018.g720 ⟨a719, a718, trivial, trivial, a716, trivial⟩

theorem a721 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0018.g721 ⟨a720, a715, trivial⟩

theorem a722 : GoodAt (mkPar 11 5) tab11 [1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g722 ⟨trivial, trivial, trivial⟩

theorem a723 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0018.g723 ⟨a722, a721, trivial⟩

theorem a724 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g724 ⟨trivial, trivial, trivial⟩

theorem a725 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g725 ⟨trivial, a724, trivial⟩

theorem a726 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0018.g726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a727 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0018.g727 ⟨a726, a725, trivial, trivial⟩

theorem a728 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g728 ⟨trivial, trivial, trivial⟩

theorem a729 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0018.g729 ⟨trivial, a728, trivial, a727, trivial⟩

theorem a730 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g730 ⟨trivial, trivial, trivial⟩

theorem a731 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g731 ⟨trivial, a730, trivial⟩

theorem a732 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0018.g732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a733 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0018.g733 ⟨a732, a731, trivial, trivial, trivial⟩

theorem a734 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0018.g734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a735 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g735 ⟨trivial, a734, trivial⟩

theorem a736 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0018.g736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a737 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0018.g737 ⟨a736, a735, a733, trivial⟩

theorem a738 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g738 ⟨trivial, a737, trivial⟩

theorem a739 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g739 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a740 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0018.g740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a741 : GoodAt (mkPar 11 5) tab11 [6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g741 ⟨trivial, a740, trivial⟩

theorem a742 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0018.g742 ⟨trivial, a741, trivial, trivial, trivial, trivial, trivial, a739, trivial⟩

theorem a743 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0018.g743 ⟨a742, a738, trivial, trivial, trivial, trivial, a729, trivial⟩

theorem a744 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0018.g744 ⟨a743, a723, trivial, trivial, a701, trivial⟩

theorem a745 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0018.g745 ⟨a744, a688, trivial⟩

theorem a746 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g746 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a747 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0018.g747 ⟨a746, trivial, trivial⟩

theorem a748 : GoodAt (mkPar 11 5) tab11 [1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g748 ⟨trivial, a747, trivial⟩

theorem a749 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0018.g749 ⟨a748, a745, trivial⟩

theorem a750 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g750 ⟨trivial, trivial, trivial⟩

theorem a751 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g751 ⟨trivial, a750, trivial⟩

theorem a752 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0018.g752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a753 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0018.g753 ⟨a752, a751, trivial, trivial⟩

theorem a754 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0018.g754 ⟨a753, trivial, trivial⟩

theorem a755 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a756 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0018.g756 ⟨a755, trivial, trivial⟩

theorem a757 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g757 ⟨trivial, a756, trivial⟩

theorem a758 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0018.g758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a759 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0018.g759 ⟨a758, a757, a754, trivial⟩

theorem a760 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g760 ⟨trivial, trivial, trivial, trivial⟩

theorem a761 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0019.g761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a762 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0019.g762 ⟨a761, trivial, trivial, trivial, trivial, trivial⟩

theorem a763 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0019.g763 ⟨a762, trivial, trivial⟩

theorem a764 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0019.g764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a765 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0019.g765 ⟨a764, trivial, a763, trivial⟩

theorem a766 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g766 ⟨trivial, a765, trivial⟩

theorem a767 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0019.g767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a768 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0019.g768 ⟨trivial, trivial, trivial⟩

theorem a769 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g769 ⟨trivial, a768, trivial⟩

theorem a770 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g770 ⟨trivial, a769, trivial⟩

theorem a771 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0019.g771 ⟨trivial, a770, trivial, trivial⟩

theorem a772 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0019.g772 ⟨trivial, trivial, trivial, a771, trivial⟩

theorem a773 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g773 ⟨trivial, a772, trivial⟩

theorem a774 : GoodAt (mkPar 11 5) tab11 [0, 7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a775 : GoodAt (mkPar 11 5) tab11 [7, 6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g775 ⟨trivial, a774, trivial⟩

theorem a776 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0019.g776 ⟨trivial, a775, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a777 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0019.g777 ⟨a776, a773, trivial, trivial, trivial, trivial, a767, trivial⟩

theorem a778 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0019.g778 ⟨a777, a766, a760, a759, trivial⟩

theorem a779 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0019.g779 ⟨trivial, trivial, trivial⟩

theorem a780 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g780 ⟨trivial, a779, trivial⟩

theorem a781 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0019.g781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a782 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0019.g782 ⟨a781, a780, trivial, trivial, trivial⟩

theorem a783 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0019.g783 ⟨a782, trivial, trivial⟩

theorem a784 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g784 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a785 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0019.g785 ⟨a784, a783, trivial⟩

theorem a786 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0019.g786 ⟨trivial, trivial, trivial⟩

theorem a787 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0019.g787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a788 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0019.g788 ⟨a787, trivial, trivial, trivial, trivial, a786, trivial⟩

theorem a789 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0019.g789 ⟨a788, trivial, trivial⟩

theorem a790 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g790 ⟨trivial, trivial, trivial, trivial⟩

theorem a791 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0019.g791 ⟨trivial, trivial, trivial, trivial, a790, trivial⟩

theorem a792 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0019.g792 ⟨a791, a789, trivial⟩

theorem a793 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g793 ⟨trivial, a792, trivial⟩

theorem a794 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0019.g794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a795 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0019.g795 ⟨a794, trivial, trivial⟩

theorem a796 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0019.g796 ⟨trivial, trivial, a795, trivial⟩

theorem a797 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g797 ⟨trivial, trivial, trivial, trivial⟩

theorem a798 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0019.g798 ⟨trivial, trivial, trivial⟩

theorem a799 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g799 ⟨trivial, a798, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
