module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0016
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0017
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0018
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0019
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0001
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0002
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a640 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0016.g640 ⟨a639, a638, trivial, trivial, trivial, trivial, trivial⟩

theorem a641 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g641 ⟨trivial, a640, trivial⟩

theorem a642 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g642 ⟨trivial, a641, trivial⟩

theorem a643 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0016.g643 ⟨trivial, trivial, trivial, trivial⟩

theorem a644 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0016.g644 ⟨trivial, trivial, a643, trivial⟩

theorem a645 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g645 ⟨trivial, a644, trivial⟩

theorem a646 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0016.g646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a647 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0016.g647 ⟨a646, a645, trivial, trivial, trivial, trivial⟩

theorem a648 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g648 ⟨trivial, a647, trivial⟩

theorem a649 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0016.g649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a650 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0016.g650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a649, trivial⟩

theorem a651 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 30 Block0016.g651 ⟨a650, a648, a642, trivial, trivial, trivial, trivial, a636, trivial⟩

theorem a652 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0016.g652 ⟨a651, a621, a598, a578, trivial, trivial, trivial, a574, trivial⟩

theorem a653 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0016.g653 ⟨a652, a510, a436, a354, trivial, trivial, a342, trivial⟩

theorem a654 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0016.g654 ⟨a653, a186, trivial, trivial⟩

theorem a655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g655 ⟨trivial, trivial, trivial⟩

theorem a656 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g656 ⟨trivial, a655, trivial⟩

theorem a657 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g657 ⟨trivial, trivial, trivial⟩

theorem a658 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0016.g658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a659 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0016.g659 ⟨a658, trivial, a657, trivial⟩

theorem a660 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g660 ⟨trivial, trivial, trivial⟩

theorem a661 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g661 ⟨trivial, a660, trivial⟩

theorem a662 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0016.g662 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a663 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0016.g663 ⟨trivial, trivial, trivial, trivial, trivial, a662, trivial⟩

theorem a664 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0016.g664 ⟨a663, a661, trivial, trivial, trivial, a659, trivial⟩

theorem a665 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0016.g665 ⟨a664, a656, trivial, trivial⟩

theorem a666 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g666 ⟨trivial, a665, trivial⟩

theorem a667 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0016.g667 ⟨trivial, trivial, trivial, trivial⟩

theorem a668 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0016.g668 ⟨a667, a666, trivial⟩

theorem a669 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g669 ⟨trivial, trivial, trivial⟩

theorem a670 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0016.g670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a671 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g671 ⟨trivial, a670, trivial⟩

theorem a672 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0016.g672 ⟨trivial, trivial, a671, trivial⟩

theorem a673 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0016.g673 ⟨trivial, trivial, trivial, trivial⟩

theorem a674 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g674 ⟨trivial, a673, trivial⟩

theorem a675 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0016.g675 ⟨trivial, a674, trivial, trivial, trivial, trivial, trivial, a672, trivial⟩

theorem a676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0016.g676 ⟨a675, trivial, a669, trivial, trivial⟩

theorem a677 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0016.g677 ⟨trivial, trivial, trivial⟩

theorem a678 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0016.g678 ⟨trivial, a677, trivial⟩

theorem a679 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0016.g679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a680 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0017.g680 ⟨a679, a678, trivial, trivial, trivial⟩

theorem a681 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g681 ⟨trivial, a680, trivial⟩

theorem a682 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g682 ⟨trivial, a681, trivial⟩

theorem a683 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0017.g683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a684 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0017.g684 ⟨a683, trivial, trivial, trivial⟩

theorem a685 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0017.g685 ⟨a684, trivial⟩

theorem a686 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0017.g686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a687 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g687 ⟨trivial, trivial, trivial⟩

theorem a688 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 222 Block0017.g688 ⟨trivial, trivial, a687, trivial, trivial, trivial, trivial, a686, trivial⟩

theorem a689 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0017.g689 ⟨a688, a685, a682, trivial, trivial, trivial, a676, trivial⟩

theorem a690 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0017.g690 ⟨a689, a668, trivial, trivial⟩

theorem a691 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g691 ⟨trivial, trivial, trivial⟩

theorem a692 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0017.g692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a693 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0017.g693 ⟨a692, a691, trivial, trivial⟩

theorem a694 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g694 ⟨trivial, a693, trivial⟩

theorem a695 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0017.g695 ⟨a694, a690, trivial⟩

theorem a696 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0017.g696 ⟨a695, a654, trivial⟩

theorem a697 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g697 ⟨trivial, trivial, trivial⟩

theorem a698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g698 ⟨trivial, a697, trivial⟩

theorem a699 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g699 ⟨trivial, a698, trivial⟩

theorem a700 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a701 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g701 ⟨trivial, a700, trivial⟩

theorem a702 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0017.g702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a703 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0017.g703 ⟨a702, trivial, a701, trivial⟩

theorem a704 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g704 ⟨trivial, trivial, trivial⟩

theorem a705 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g705 ⟨trivial, a704, trivial⟩

theorem a706 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a707 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0017.g707 ⟨trivial, trivial, trivial, trivial, trivial, a706, trivial⟩

theorem a708 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0017.g708 ⟨a707, a705, trivial, trivial, trivial, a703, trivial⟩

theorem a709 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0017.g709 ⟨a708, a699, trivial, trivial⟩

theorem a710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g710 ⟨trivial, trivial, trivial⟩

theorem a711 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g711 ⟨trivial, a710, trivial⟩

theorem a712 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g712 ⟨trivial, trivial, trivial⟩

theorem a713 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0017.g713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a714 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0017.g714 ⟨a713, trivial, a712, trivial⟩

theorem a715 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0017.g715 ⟨trivial, trivial, trivial⟩

theorem a716 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0017.g716 ⟨trivial, a715, trivial⟩

theorem a717 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0017.g717 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a718 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0017.g718 ⟨trivial, trivial, trivial, trivial, trivial, a717, trivial⟩

theorem a719 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0017.g719 ⟨a718, a716, trivial, trivial, trivial, a714, trivial⟩

theorem a720 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0018.g720 ⟨a719, a711, trivial, trivial⟩

theorem a721 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g721 ⟨trivial, a720, trivial⟩

theorem a722 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0018.g722 ⟨trivial, trivial, trivial, trivial⟩

theorem a723 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0018.g723 ⟨trivial, trivial, trivial, a722, trivial⟩

theorem a724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0018.g724 ⟨a723, a721, trivial, a709, trivial⟩

theorem a725 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g725 ⟨trivial, trivial, trivial⟩

theorem a726 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g726 ⟨trivial, a725, trivial⟩

theorem a727 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g727 ⟨trivial, a726, trivial⟩

theorem a728 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0018.g728 ⟨trivial, trivial, trivial⟩

theorem a729 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0018.g729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a730 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0018.g730 ⟨a729, trivial, a728, trivial⟩

theorem a731 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0018.g731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a732 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0018.g732 ⟨trivial, trivial, trivial, trivial, trivial, a731, trivial⟩

theorem a733 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0018.g733 ⟨a732, trivial, trivial, trivial, trivial, a730, trivial⟩

theorem a734 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0018.g734 ⟨a733, a727, trivial, trivial⟩

theorem a735 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g735 ⟨trivial, a734, trivial⟩

theorem a736 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g736 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g737 ⟨trivial, a736, trivial⟩

theorem a738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g738 ⟨trivial, a737, trivial⟩

theorem a739 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g739 ⟨trivial, a738, trivial⟩

theorem a740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g740 ⟨trivial, a739, trivial⟩

theorem a741 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g741 ⟨trivial, a740, trivial⟩

theorem a742 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0018.g742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a743 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0018.g743 ⟨a742, a741, trivial, trivial⟩

theorem a744 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0018.g744 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a745 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0018.g745 ⟨trivial, trivial, trivial, trivial⟩

theorem a746 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g746 ⟨trivial, a745, trivial⟩

theorem a747 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g747 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a748 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 4 Block0018.g748 ⟨a747, a746, trivial, a744, a743, trivial⟩

theorem a749 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0018.g749 ⟨a748, a735, a724, trivial⟩

theorem a750 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0018.g750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a751 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0018.g751 ⟨a750, trivial, trivial, trivial, trivial, trivial⟩

theorem a752 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g752 ⟨trivial, a751, trivial⟩

theorem a753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g753 ⟨trivial, a752, trivial⟩

theorem a754 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g754 ⟨trivial, a753, trivial⟩

theorem a755 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0018.g755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a756 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g756 ⟨trivial, a755, trivial⟩

theorem a757 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g757 ⟨trivial, a756, trivial⟩

theorem a758 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g758 ⟨trivial, a757, trivial⟩

theorem a759 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0018.g759 ⟨trivial, a758, trivial⟩

theorem a760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0019.g760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g761 ⟨trivial, a760, trivial⟩

theorem a762 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g762 ⟨trivial, a761, trivial⟩

theorem a763 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g763 ⟨trivial, a762, trivial⟩

theorem a764 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0019.g764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a763, trivial⟩

theorem a765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0019.g765 ⟨a764, a759, trivial, trivial, a754, trivial⟩

theorem a766 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0019.g766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a767 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g767 ⟨trivial, a766, trivial⟩

theorem a768 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g768 ⟨trivial, a767, trivial⟩

theorem a769 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g769 ⟨trivial, a768, trivial⟩

theorem a770 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0019.g770 ⟨trivial, trivial, trivial, trivial, trivial, a769, trivial⟩

theorem a771 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0019.g771 ⟨a770, a765, trivial⟩

theorem a772 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g772 ⟨trivial, trivial, trivial, trivial⟩

theorem a773 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0019.g773 ⟨trivial, a772, trivial, trivial, trivial, trivial, trivial⟩

theorem a774 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0019.g774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a775 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g775 ⟨trivial, a774, trivial⟩

theorem a776 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0019.g776 ⟨trivial, a775, trivial, a773, trivial⟩

theorem a777 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g777 ⟨trivial, a776, trivial⟩

theorem a778 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0019.g778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a779 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0019.g779 ⟨a778, trivial, a777, trivial⟩

theorem a780 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g780 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a781 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g781 ⟨trivial, a780, trivial⟩

theorem a782 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0019.g783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0019.g784 ⟨trivial, trivial, trivial, a783, trivial⟩

theorem a785 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g785 ⟨trivial, a784, trivial⟩

theorem a786 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0019.g786 ⟨trivial, trivial, a785, trivial⟩

theorem a787 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g787 ⟨trivial, a786, trivial⟩

theorem a788 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0019.g788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a789 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g789 ⟨trivial, a788, trivial⟩

theorem a790 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0019.g790 ⟨trivial, trivial, a789, trivial⟩

theorem a791 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0019.g791 ⟨trivial, trivial, trivial, trivial⟩

theorem a792 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0019.g792 ⟨a791, trivial⟩

theorem a793 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0019.g793 ⟨a792, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a790, trivial⟩

theorem a794 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0019.g794 ⟨a793, a787, trivial, a782, a781, trivial, trivial, a779, trivial⟩

theorem a795 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0019.g795 ⟨a794, trivial, a771, trivial, trivial⟩

theorem a796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0019.g796 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a797 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g797 ⟨trivial, a796, trivial⟩

theorem a798 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0019.g798 ⟨trivial, a797, trivial, trivial⟩

theorem a799 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0019.g799 ⟨trivial, a798, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
