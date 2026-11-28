module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2516
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2517
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2518
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2519
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0628

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a100640 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2516.g100640 ⟨trivial, a100639, a100637, trivial⟩

theorem a100641 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2516.g100641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100642 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2516.g100642 ⟨a100641, trivial, trivial, trivial⟩

theorem a100643 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2516.g100643 ⟨trivial, trivial, trivial⟩

theorem a100644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2516.g100644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100645 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2516.g100645 ⟨trivial, trivial, trivial⟩

theorem a100646 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2516.g100646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100647 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2516.g100647 ⟨a100646, a100645, trivial, trivial, trivial, trivial, a100644, trivial⟩

theorem a100648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2516.g100648 ⟨a100647, a100643, a100642, trivial⟩

theorem a100649 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2516.g100649 ⟨trivial, a100648, trivial⟩

theorem a100650 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2516.g100650 ⟨trivial, trivial, trivial, trivial⟩

theorem a100651 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2516.g100651 ⟨trivial, trivial, trivial⟩

theorem a100652 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2516.g100652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100653 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2516.g100653 ⟨a100652, trivial, a100651, a100650, trivial⟩

theorem a100654 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2516.g100654 ⟨trivial, trivial, trivial, trivial⟩

theorem a100655 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2516.g100655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100656 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2516.g100656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100657 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2516.g100657 ⟨trivial, a100656, trivial⟩

theorem a100658 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2516.g100658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100659 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2516.g100659 ⟨a100658, a100657, trivial, a100655, trivial⟩

theorem a100660 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2516.g100660 ⟨trivial, a100659, trivial⟩

theorem a100661 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2516.g100661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100662 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2516.g100662 ⟨a100661, a100660, trivial, a100654, trivial, trivial, trivial, a100653, trivial⟩

theorem a100663 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2516.g100663 ⟨a100662, a100649, a100640, trivial, trivial⟩

theorem a100664 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2516.g100664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100665 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2516.g100665 ⟨trivial, a100664, trivial⟩

theorem a100666 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2516.g100666 ⟨a100665, a100663, trivial⟩

theorem a100667 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2516.g100667 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100668 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2516.g100668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100669 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2516.g100669 ⟨trivial, a100668, trivial⟩

theorem a100670 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2516.g100670 ⟨trivial, a100669, a100667, trivial⟩

theorem a100671 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2516.g100671 ⟨a100670, a100666, a100635, trivial⟩

theorem a100672 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2516.g100672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100673 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2516.g100673 ⟨a100672, trivial, trivial, trivial⟩

theorem a100674 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2516.g100674 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100675 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2516.g100675 ⟨a100674, trivial, trivial, trivial⟩

theorem a100676 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2516.g100676 ⟨trivial, a100675, trivial⟩

theorem a100677 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2516.g100677 ⟨trivial, a100676, trivial, a100673, trivial⟩

theorem a100678 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2516.g100678 ⟨trivial, trivial, trivial, trivial⟩

theorem a100679 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2516.g100679 ⟨trivial, a100678, trivial⟩

theorem a100680 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2517.g100680 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100681 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2517.g100681 ⟨a100680, a100679, a100677, trivial⟩

theorem a100682 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2517.g100682 ⟨trivial, trivial, trivial, trivial⟩

theorem a100683 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2517.g100683 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100684 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2517.g100684 ⟨trivial, a100683, trivial⟩

theorem a100685 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2517.g100685 ⟨trivial, trivial, trivial, trivial⟩

theorem a100686 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2517.g100686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100685, trivial⟩

theorem a100687 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block2517.g100687 ⟨a100686, trivial, a100684, a100682, trivial⟩

theorem a100688 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2517.g100688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100689 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2517.g100689 ⟨trivial, trivial, trivial, a100688, trivial⟩

theorem a100690 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2517.g100690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100691 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2517.g100691 ⟨trivial, trivial, trivial, trivial⟩

theorem a100692 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2517.g100692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100693 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2517.g100693 ⟨a100692, trivial, a100691, trivial⟩

theorem a100694 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2517.g100694 ⟨trivial, a100693, trivial⟩

theorem a100695 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2517.g100695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100696 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2517.g100696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a100695, trivial⟩

theorem a100697 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2517.g100697 ⟨a100696, a100694, a100690, a100689, trivial, trivial, trivial, a100687, trivial⟩

theorem a100698 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2517.g100698 ⟨a100697, a100681, trivial, trivial⟩

theorem a100699 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2517.g100699 ⟨trivial, a100698, trivial⟩

theorem a100700 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2517.g100700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100701 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2517.g100701 ⟨trivial, trivial, trivial, a100700, trivial⟩

theorem a100702 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2517.g100702 ⟨trivial, trivial, trivial, trivial⟩

theorem a100703 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2517.g100703 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100704 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2517.g100704 ⟨trivial, a100703, trivial⟩

theorem a100705 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2517.g100705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100706 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2517.g100706 ⟨a100705, a100704, a100702, trivial⟩

theorem a100707 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2517.g100707 ⟨trivial, a100706, trivial⟩

theorem a100708 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2517.g100708 ⟨trivial, trivial, trivial, trivial⟩

theorem a100709 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2517.g100709 ⟨a100708, trivial⟩

theorem a100710 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2517.g100710 ⟨a100709, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100711 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2517.g100711 ⟨a100710, a100707, a100701, trivial, trivial⟩

theorem a100712 : GoodAt (mkPar 12 5) tab12 [3, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2517.g100712 ⟨trivial, trivial, trivial, trivial⟩

theorem a100713 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2517.g100713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100714 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2517.g100714 ⟨trivial, trivial, a100713, trivial⟩

theorem a100715 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2517.g100715 ⟨trivial, trivial, a100714, trivial⟩

theorem a100716 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2517.g100716 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100717 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2517.g100717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100718 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2517.g100718 ⟨a100717, trivial, trivial, trivial, trivial⟩

theorem a100719 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2517.g100719 ⟨trivial, a100718, trivial⟩

theorem a100720 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 5, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2518.g100720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100721 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2518.g100721 ⟨a100720, a100719, trivial, trivial, trivial, trivial⟩

theorem a100722 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2518.g100722 ⟨trivial, a100721, trivial⟩

theorem a100723 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2518.g100723 ⟨trivial, a100722, a100716, trivial⟩

theorem a100724 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2518.g100724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100725 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2518.g100725 ⟨trivial, trivial, trivial, trivial⟩

theorem a100726 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2518.g100726 ⟨trivial, a100725, trivial⟩

theorem a100727 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2518.g100727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100728 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2518.g100728 ⟨a100727, a100726, a100724, trivial, trivial⟩

theorem a100729 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2518.g100729 ⟨trivial, a100728, trivial⟩

theorem a100730 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2518.g100730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100731 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2518.g100731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100730, trivial⟩

theorem a100732 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2518.g100732 ⟨a100731, a100729, a100723, a100715, a100712, trivial, trivial, a100711, trivial⟩

theorem a100733 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2518.g100733 ⟨a100732, a100699, a100671, a100625, trivial, trivial, a100612, trivial⟩

theorem a100734 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2518.g100734 ⟨a100733, a100573, trivial, trivial⟩

theorem a100735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2518.g100735 ⟨trivial, trivial, trivial⟩

theorem a100736 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2518.g100736 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100737 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2518.g100737 ⟨a100736, trivial, trivial, trivial, a100735, trivial⟩

theorem a100738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2518.g100738 ⟨a100737, trivial, trivial, trivial⟩

theorem a100739 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2518.g100739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100740 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2518.g100740 ⟨a100739, trivial, trivial, trivial, trivial⟩

theorem a100741 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2518.g100741 ⟨trivial, trivial, trivial⟩

theorem a100742 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2518.g100742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100743 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2518.g100743 ⟨a100742, a100741, trivial, trivial, trivial, a100740, trivial⟩

theorem a100744 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2518.g100744 ⟨a100743, trivial, a100738, trivial⟩

theorem a100745 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2518.g100745 ⟨trivial, trivial, trivial⟩

theorem a100746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2518.g100746 ⟨a100745, a100744, trivial⟩

theorem a100747 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2518.g100747 ⟨trivial, trivial, trivial, trivial⟩

theorem a100748 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2518.g100748 ⟨a100747, a100746, trivial⟩

theorem a100749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2518.g100749 ⟨trivial, trivial, trivial⟩

theorem a100750 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2518.g100750 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100751 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2518.g100751 ⟨trivial, a100750, trivial⟩

theorem a100752 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2518.g100752 ⟨trivial, trivial, trivial, trivial, trivial, a100751, trivial⟩

theorem a100753 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2518.g100753 ⟨a100752, a100749, trivial, trivial⟩

theorem a100754 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2518.g100754 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100755 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2518.g100755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100756 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2518.g100756 ⟨trivial, a100755, trivial⟩

theorem a100757 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2518.g100757 ⟨trivial, a100756, trivial, trivial, trivial, trivial, trivial, a100754, trivial⟩

theorem a100758 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2518.g100758 ⟨a100757, trivial, trivial, a100753, trivial⟩

theorem a100759 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2518.g100759 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100760 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2519.g100760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100761 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100761 ⟨trivial, a100760, trivial⟩

theorem a100762 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2519.g100762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100763 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2519.g100763 ⟨a100762, a100761, trivial, a100759, trivial⟩

theorem a100764 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100764 ⟨trivial, a100763, trivial⟩

theorem a100765 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100765 ⟨trivial, a100764, trivial⟩

theorem a100766 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2519.g100766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100767 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2519.g100767 ⟨a100766, trivial, trivial, trivial⟩

theorem a100768 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2519.g100768 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100769 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2519.g100769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100768, trivial⟩

theorem a100770 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2519.g100770 ⟨a100769, trivial, a100767, trivial⟩

theorem a100771 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100771 ⟨trivial, a100770, trivial⟩

theorem a100772 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2519.g100772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100773 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2519.g100773 ⟨trivial, trivial, trivial, trivial, a100772, trivial⟩

theorem a100774 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2519.g100774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100775 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100775 ⟨trivial, a100774, trivial⟩

theorem a100776 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100776 ⟨trivial, a100775, trivial⟩

theorem a100777 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2519.g100777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100778 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100778 ⟨trivial, a100777, trivial⟩

theorem a100779 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2519.g100779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100780 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2519.g100780 ⟨a100779, a100778, a100776, trivial, trivial, trivial, trivial, a100773, trivial⟩

theorem a100781 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2519.g100781 ⟨a100780, a100771, a100765, trivial, trivial, trivial, a100758, trivial⟩

theorem a100782 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2519.g100782 ⟨a100781, a100748, trivial, trivial⟩

theorem a100783 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2519.g100783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100784 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2519.g100784 ⟨a100783, trivial, trivial, trivial⟩

theorem a100785 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100785 ⟨trivial, a100784, trivial⟩

theorem a100786 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2519.g100786 ⟨a100785, a100782, trivial⟩

theorem a100787 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2519.g100787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100788 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2519.g100788 ⟨a100787, trivial, trivial, trivial⟩

theorem a100789 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2519.g100789 ⟨trivial, trivial, trivial⟩

theorem a100790 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2519.g100790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100791 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2519.g100791 ⟨a100790, a100789, trivial, trivial⟩

theorem a100792 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2519.g100792 ⟨a100791, trivial⟩

theorem a100793 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2519.g100793 ⟨trivial, a100792, a100788, trivial⟩

theorem a100794 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2519.g100794 ⟨a100793, a100786, trivial⟩

theorem a100795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2519.g100795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100796 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100796 ⟨trivial, a100795, trivial⟩

theorem a100797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2519.g100797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100798 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2519.g100798 ⟨trivial, a100797, trivial⟩

theorem a100799 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2519.g100799 ⟨trivial, a100798, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
