module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2016
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2017
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2018
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2019
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0503

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a80640 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80640 ⟨trivial, a80639, trivial⟩

theorem a80641 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 494 Block2016.g80641 ⟨trivial, trivial, trivial, trivial, a80640, trivial, trivial, trivial, a80638, trivial⟩

theorem a80642 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2016.g80642 ⟨a80641, a80636, a80633, a80630, trivial, trivial, a80627, trivial⟩

theorem a80643 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2016.g80643 ⟨a80642, trivial, trivial, trivial⟩

theorem a80644 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80644 ⟨trivial, a80643, trivial⟩

theorem a80645 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2016.g80645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80646 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2016.g80646 ⟨a80645, trivial, trivial, trivial, trivial⟩

theorem a80647 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2016.g80647 ⟨trivial, trivial, trivial⟩

theorem a80648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2016.g80648 ⟨trivial, trivial, a80647, trivial⟩

theorem a80649 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80649 ⟨trivial, a80648, trivial⟩

theorem a80650 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2016.g80650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80651 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2016.g80651 ⟨a80650, a80649, trivial, trivial, trivial⟩

theorem a80652 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80652 ⟨trivial, a80651, trivial⟩

theorem a80653 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2016.g80653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80654 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2016.g80654 ⟨a80653, a80652, trivial, trivial, trivial, trivial, a80646, trivial⟩

theorem a80655 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2016.g80655 ⟨a80654, a80644, trivial, trivial, trivial⟩

theorem a80656 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2016.g80656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80657 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80657 ⟨trivial, a80656, trivial⟩

theorem a80658 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2016.g80658 ⟨a80657, a80655, trivial⟩

theorem a80659 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2016.g80659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80660 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2016.g80660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80661 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2016.g80661 ⟨a80660, trivial, trivial, trivial⟩

theorem a80662 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80662 ⟨trivial, a80661, trivial⟩

theorem a80663 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2016.g80663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80664 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2016.g80664 ⟨a80663, a80662, trivial, a80659, trivial, trivial⟩

theorem a80665 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2016.g80665 ⟨trivial, trivial, trivial, trivial⟩

theorem a80666 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2016.g80666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80667 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2016.g80667 ⟨a80666, trivial, a80665, trivial, trivial⟩

theorem a80668 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80668 ⟨trivial, a80667, trivial⟩

theorem a80669 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2016.g80669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80670 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2016.g80670 ⟨a80669, a80668, trivial, trivial, trivial, trivial⟩

theorem a80671 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80671 ⟨trivial, a80670, trivial⟩

theorem a80672 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2016.g80672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80673 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2016.g80673 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80674 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80674 ⟨trivial, a80673, trivial⟩

theorem a80675 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2016.g80675 ⟨trivial, a80674, trivial, trivial, trivial, trivial, trivial⟩

theorem a80676 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2016.g80676 ⟨trivial, a80675, trivial⟩

theorem a80677 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2016.g80677 ⟨trivial, a80676, trivial, trivial, trivial, trivial, trivial, a80672, trivial⟩

theorem a80678 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2016.g80678 ⟨a80677, a80671, trivial, trivial, trivial, trivial, a80664, trivial⟩

theorem a80679 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2016.g80679 ⟨a80678, a80658, trivial, trivial, a80621, trivial⟩

theorem a80680 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2017.g80680 ⟨a80679, a80571, trivial⟩

theorem a80681 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2017.g80681 ⟨trivial, trivial, trivial, trivial⟩

theorem a80682 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2017.g80682 ⟨trivial, trivial, trivial⟩

theorem a80683 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2017.g80683 ⟨trivial, trivial, trivial⟩

theorem a80684 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80684 ⟨trivial, a80683, trivial⟩

theorem a80685 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2017.g80685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80686 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2017.g80686 ⟨a80685, a80684, a80682, trivial, trivial, a80681, trivial⟩

theorem a80687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2017.g80687 ⟨a80686, trivial, trivial⟩

theorem a80688 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80688 ⟨trivial, a80687, trivial⟩

theorem a80689 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2017.g80689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80690 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2017.g80690 ⟨a80689, trivial, trivial⟩

theorem a80691 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2017.g80691 ⟨trivial, trivial, trivial, trivial⟩

theorem a80692 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80692 ⟨trivial, a80691, trivial⟩

theorem a80693 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2017.g80693 ⟨trivial, a80692, trivial, trivial, trivial, a80690, trivial⟩

theorem a80694 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2017.g80694 ⟨a80693, a80688, trivial, trivial⟩

theorem a80695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2017.g80695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80696 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2017.g80696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80697 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80697 ⟨trivial, a80696, trivial⟩

theorem a80698 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2017.g80698 ⟨trivial, a80697, trivial, trivial, a80695, trivial⟩

theorem a80699 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2017.g80699 ⟨a80698, a80694, trivial⟩

theorem a80700 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80700 ⟨trivial, a80699, trivial⟩

theorem a80701 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2017.g80701 ⟨a80700, a80680, trivial⟩

theorem a80702 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2017.g80702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80703 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2017.g80703 ⟨a80702, trivial, trivial, trivial⟩

theorem a80704 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80704 ⟨trivial, a80703, trivial⟩

theorem a80705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2017.g80705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80706 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2017.g80706 ⟨a80705, a80704, trivial⟩

theorem a80707 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2017.g80707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2017.g80708 ⟨a80707, trivial, a80706, trivial⟩

theorem a80709 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2017.g80709 ⟨trivial, trivial, trivial⟩

theorem a80710 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2017.g80710 ⟨trivial, trivial, trivial⟩

theorem a80711 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2017.g80711 ⟨trivial, a80710, a80709, trivial, trivial⟩

theorem a80712 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2017.g80712 ⟨trivial, trivial, trivial⟩

theorem a80713 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2017.g80713 ⟨trivial, a80712, a80711, trivial⟩

theorem a80714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2017.g80714 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80715 ⟨trivial, a80714, trivial⟩

theorem a80716 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80716 ⟨trivial, a80715, trivial⟩

theorem a80717 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2017.g80717 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80718 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2017.g80718 ⟨a80717, a80716, trivial⟩

theorem a80719 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2017.g80719 ⟨trivial, a80718, trivial⟩

theorem a80720 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2018.g80720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80721 ⟨trivial, a80720, trivial⟩

theorem a80722 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2018.g80722 ⟨trivial, trivial, a80721, trivial⟩

theorem a80723 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2018.g80723 ⟨trivial, trivial, trivial, a80722, trivial⟩

theorem a80724 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2018.g80724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80725 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2018.g80725 ⟨trivial, trivial, a80724, trivial⟩

theorem a80726 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2018.g80726 ⟨trivial, trivial, trivial, trivial⟩

theorem a80727 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80727 ⟨trivial, a80726, trivial⟩

theorem a80728 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80728 ⟨trivial, a80727, trivial⟩

theorem a80729 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80729 ⟨trivial, a80728, trivial⟩

theorem a80730 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2018.g80730 ⟨trivial, trivial, trivial⟩

theorem a80731 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2018.g80731 ⟨trivial, trivial, a80730, trivial⟩

theorem a80732 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80732 ⟨trivial, a80731, trivial⟩

theorem a80733 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2018.g80733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80734 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block2018.g80734 ⟨a80733, a80732, a80729, trivial, a80725, trivial, trivial, trivial, a80723, trivial⟩

theorem a80735 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2018.g80735 ⟨a80734, a80719, a80713, trivial, trivial, a80708, trivial⟩

theorem a80736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2018.g80736 ⟨a80735, trivial, trivial⟩

theorem a80737 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80737 ⟨trivial, a80736, trivial⟩

theorem a80738 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2018.g80738 ⟨trivial, trivial, trivial⟩

theorem a80739 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80739 ⟨trivial, a80738, trivial⟩

theorem a80740 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80740 ⟨trivial, a80739, trivial⟩

theorem a80741 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2018.g80741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80742 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2018.g80742 ⟨a80741, a80740, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80743 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2018.g80743 ⟨a80742, trivial, trivial⟩

theorem a80744 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2018.g80744 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80745 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2018.g80745 ⟨trivial, trivial, trivial, trivial⟩

theorem a80746 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2018.g80746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80747 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2018.g80747 ⟨a80746, trivial, trivial, trivial⟩

theorem a80748 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80748 ⟨trivial, a80747, trivial⟩

theorem a80749 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80749 ⟨trivial, a80748, trivial⟩

theorem a80750 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80750 ⟨trivial, a80749, trivial⟩

theorem a80751 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80751 ⟨trivial, a80750, trivial⟩

theorem a80752 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2018.g80752 ⟨trivial, trivial, trivial, trivial⟩

theorem a80753 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80753 ⟨trivial, a80752, trivial⟩

theorem a80754 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2018.g80754 ⟨trivial, a80753, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80755 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2018.g80755 ⟨a80754, a80751, trivial, trivial⟩

theorem a80756 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80756 ⟨trivial, a80755, trivial⟩

theorem a80757 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2018.g80757 ⟨trivial, trivial, trivial⟩

theorem a80758 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2018.g80758 ⟨trivial, a80757, trivial, trivial, trivial⟩

theorem a80759 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2018.g80759 ⟨trivial, a80758, trivial⟩

theorem a80760 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2019.g80760 ⟨trivial, a80759, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80761 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2019.g80761 ⟨a80760, a80756, a80745, a80744, trivial, trivial, a80743, trivial⟩

theorem a80762 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2019.g80762 ⟨a80761, a80737, trivial, trivial⟩

theorem a80763 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2019.g80763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2019.g80764 ⟨a80763, trivial, trivial⟩

theorem a80765 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2019.g80765 ⟨trivial, trivial, a80764, trivial⟩

theorem a80766 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2019.g80766 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80767 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2019.g80767 ⟨a80766, trivial, trivial⟩

theorem a80768 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80768 ⟨trivial, a80767, trivial⟩

theorem a80769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80769 ⟨trivial, a80768, trivial⟩

theorem a80770 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2019.g80770 ⟨trivial, trivial, a80769, trivial⟩

theorem a80771 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2019.g80771 ⟨trivial, trivial, trivial, trivial⟩

theorem a80772 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80772 ⟨trivial, a80771, trivial⟩

theorem a80773 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2019.g80773 ⟨trivial, trivial, trivial, trivial⟩

theorem a80774 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2019.g80774 ⟨trivial, trivial, trivial, a80773, trivial⟩

theorem a80775 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2019.g80775 ⟨trivial, trivial, trivial, trivial⟩

theorem a80776 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80776 ⟨trivial, a80775, trivial⟩

theorem a80777 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80777 ⟨trivial, a80776, trivial⟩

theorem a80778 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80778 ⟨trivial, a80777, trivial⟩

theorem a80779 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2019.g80779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80780 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 190 Block2019.g80780 ⟨a80779, trivial, a80778, trivial, trivial, trivial, trivial, trivial, a80774, trivial⟩

theorem a80781 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2019.g80781 ⟨a80780, trivial, a80772, trivial, trivial, a80770, trivial⟩

theorem a80782 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2019.g80782 ⟨a80781, trivial, trivial⟩

theorem a80783 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80783 ⟨trivial, a80782, trivial⟩

theorem a80784 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2019.g80784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2019.g80785 ⟨a80784, trivial, trivial, trivial⟩

theorem a80786 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2019.g80786 ⟨trivial, trivial, trivial, trivial⟩

theorem a80787 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2019.g80787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80788 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2019.g80788 ⟨a80787, trivial, trivial⟩

theorem a80789 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80789 ⟨trivial, a80788, trivial⟩

theorem a80790 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2019.g80790 ⟨trivial, a80789, trivial, trivial⟩

theorem a80791 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2019.g80791 ⟨trivial, trivial, trivial⟩

theorem a80792 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80792 ⟨trivial, a80791, trivial⟩

theorem a80793 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2019.g80793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80794 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2019.g80794 ⟨a80793, a80792, trivial, trivial⟩

theorem a80795 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80795 ⟨trivial, a80794, trivial⟩

theorem a80796 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2019.g80796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80797 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2019.g80797 ⟨a80796, a80795, a80790, a80786, trivial, trivial, a80785, trivial⟩

theorem a80798 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2019.g80798 ⟨a80797, a80783, trivial, trivial⟩

theorem a80799 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2019.g80799 ⟨trivial, a80798, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
