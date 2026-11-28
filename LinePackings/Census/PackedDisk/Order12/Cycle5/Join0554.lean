module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2216
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2217
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2218
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2219
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0551
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0552
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0553

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a88640 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2216.g88640 ⟨trivial, trivial, trivial, trivial⟩

theorem a88641 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2216.g88641 ⟨trivial, a88640, a88639, trivial⟩

theorem a88642 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2216.g88642 ⟨trivial, a88641, trivial⟩

theorem a88643 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2216.g88643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2216.g88644 ⟨a88643, a88642, a88638, a88635, trivial⟩

theorem a88645 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2216.g88645 ⟨trivial, a88644, trivial⟩

theorem a88646 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2216.g88646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88647 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2216.g88647 ⟨a88646, a88645, trivial, a88633, trivial⟩

theorem a88648 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2216.g88648 ⟨a88647, trivial⟩

theorem a88649 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2216.g88649 ⟨trivial, a88648, a88628, trivial⟩

theorem a88650 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2216.g88650 ⟨trivial, trivial, trivial⟩

theorem a88651 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2216.g88651 ⟨trivial, a88650, trivial, trivial⟩

theorem a88652 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2216.g88652 ⟨trivial, trivial, trivial, trivial⟩

theorem a88653 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2216.g88653 ⟨trivial, a88652, trivial⟩

theorem a88654 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2216.g88654 ⟨trivial, a88653, trivial, a88651, trivial⟩

theorem a88655 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2216.g88655 ⟨trivial, a88654, trivial⟩

theorem a88656 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2216.g88656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88657 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2216.g88657 ⟨a88656, trivial⟩

theorem a88658 : GoodAt (mkPar 12 5) tab12 [7, 6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2216.g88658 ⟨a88657, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88659 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2216.g88659 ⟨a88658, a88655, a88649, a88627, trivial, trivial, trivial, a88617, trivial⟩

theorem a88660 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2216.g88660 ⟨a88659, a88609, a88585, a88536, trivial, trivial, a88529, trivial⟩

theorem a88661 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2216.g88661 ⟨a88660, a88504, a88434, trivial, trivial, a88372, trivial⟩

theorem a88662 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2216.g88662 ⟨a88661, a88255, trivial⟩

theorem a88663 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2216.g88663 ⟨trivial, trivial, trivial, trivial⟩

theorem a88664 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2216.g88664 ⟨trivial, trivial, trivial, trivial⟩

theorem a88665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2216.g88665 ⟨trivial, a88664, trivial⟩

theorem a88666 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2216.g88666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88667 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2216.g88667 ⟨a88666, a88665, a88663, trivial⟩

theorem a88668 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2216.g88668 ⟨a88667, trivial⟩

theorem a88669 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2216.g88669 ⟨trivial, a88668, trivial⟩

theorem a88670 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2216.g88670 ⟨trivial, trivial, trivial⟩

theorem a88671 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2216.g88671 ⟨a88670, trivial⟩

theorem a88672 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2216.g88672 ⟨trivial, trivial, trivial, trivial⟩

theorem a88673 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2216.g88673 ⟨a88672, trivial⟩

theorem a88674 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2216.g88674 ⟨trivial, a88673, trivial, trivial, trivial, trivial⟩

theorem a88675 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2216.g88675 ⟨a88674, a88671, a88669, trivial, trivial, trivial⟩

theorem a88676 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2216.g88676 ⟨a88675, trivial, trivial⟩

theorem a88677 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2216.g88677 ⟨a88676, trivial, trivial⟩

theorem a88678 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2216.g88678 ⟨trivial, trivial, trivial⟩

theorem a88679 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2216.g88679 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88680 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2217.g88680 ⟨a88679, trivial⟩

theorem a88681 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2217.g88681 ⟨trivial, a88680, trivial⟩

theorem a88682 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2217.g88682 ⟨trivial, trivial, a88681, trivial, trivial, trivial, trivial⟩

theorem a88683 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2217.g88683 ⟨a88682, trivial, trivial, trivial, trivial, trivial⟩

theorem a88684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2217.g88684 ⟨a88683, trivial, trivial, a88678, trivial⟩

theorem a88685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2217.g88685 ⟨a88684, a88677, trivial⟩

theorem a88686 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2217.g88686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88687 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2217.g88687 ⟨a88686, trivial, trivial⟩

theorem a88688 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2217.g88688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2217.g88689 ⟨a88688, trivial, a88687, trivial⟩

theorem a88690 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2217.g88690 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88691 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2217.g88691 ⟨a88690, trivial, trivial⟩

theorem a88692 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2217.g88692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88693 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2217.g88693 ⟨a88692, a88691, trivial⟩

theorem a88694 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2217.g88694 ⟨a88693, trivial⟩

theorem a88695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2217.g88695 ⟨trivial, trivial, trivial⟩

theorem a88696 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2217.g88696 ⟨trivial, a88695, trivial⟩

theorem a88697 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2217.g88697 ⟨trivial, a88696, trivial, trivial⟩

theorem a88698 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2217.g88698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88699 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2217.g88699 ⟨a88698, trivial, trivial, a88697, trivial⟩

theorem a88700 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2217.g88700 ⟨trivial, trivial, trivial, trivial⟩

theorem a88701 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2217.g88701 ⟨trivial, a88700, trivial⟩

theorem a88702 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2217.g88702 ⟨trivial, a88701, trivial⟩

theorem a88703 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2217.g88703 ⟨trivial, a88702, trivial⟩

theorem a88704 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2217.g88704 ⟨trivial, trivial, trivial, trivial⟩

theorem a88705 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2217.g88705 ⟨trivial, trivial, a88704, trivial⟩

theorem a88706 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2217.g88706 ⟨a88705, trivial⟩

theorem a88707 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2217.g88707 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88708 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2217.g88708 ⟨trivial, trivial, trivial⟩

theorem a88709 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block2217.g88709 ⟨trivial, trivial, a88708, trivial, trivial, trivial, trivial, a88707, trivial⟩

theorem a88710 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2217.g88710 ⟨a88709, a88706, a88703, trivial, trivial, trivial, a88699, trivial⟩

theorem a88711 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2217.g88711 ⟨a88710, a88694, trivial, trivial, a88689, trivial⟩

theorem a88712 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2217.g88712 ⟨a88711, a88685, trivial⟩

theorem a88713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2217.g88713 ⟨trivial, trivial, trivial⟩

theorem a88714 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2217.g88714 ⟨trivial, a88713, trivial⟩

theorem a88715 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2217.g88715 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2217.g88716 ⟨a88715, a88714, trivial, trivial⟩

theorem a88717 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2217.g88717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2217.g88718 ⟨a88717, trivial, trivial, trivial, trivial⟩

theorem a88719 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2217.g88719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88720 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88720 ⟨trivial, a88719, trivial⟩

theorem a88721 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2218.g88721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2218.g88722 ⟨a88721, a88720, trivial, trivial, a88718, trivial⟩

theorem a88723 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2218.g88723 ⟨a88722, a88716, trivial⟩

theorem a88724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2218.g88724 ⟨a88723, trivial⟩

theorem a88725 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88725 ⟨trivial, a88724, trivial⟩

theorem a88726 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2218.g88726 ⟨trivial, trivial, trivial, trivial⟩

theorem a88727 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88727 ⟨trivial, a88726, trivial⟩

theorem a88728 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2218.g88728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88729 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2218.g88729 ⟨a88728, a88727, trivial, trivial⟩

theorem a88730 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2218.g88730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88731 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2218.g88731 ⟨a88730, a88729, trivial⟩

theorem a88732 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2218.g88732 ⟨a88731, trivial⟩

theorem a88733 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2218.g88733 ⟨trivial, trivial, trivial, trivial⟩

theorem a88734 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88734 ⟨trivial, a88733, trivial⟩

theorem a88735 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2218.g88735 ⟨a88734, trivial⟩

theorem a88736 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2218.g88736 ⟨a88735, a88732, trivial, trivial⟩

theorem a88737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2218.g88737 ⟨a88736, a88725, trivial⟩

theorem a88738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2218.g88738 ⟨a88737, trivial⟩

theorem a88739 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2218.g88739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88740 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2218.g88740 ⟨a88739, trivial, trivial⟩

theorem a88741 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2218.g88741 ⟨trivial, trivial, trivial, trivial⟩

theorem a88742 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2218.g88742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88743 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2218.g88743 ⟨a88742, trivial, a88741, trivial⟩

theorem a88744 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88744 ⟨trivial, a88743, trivial⟩

theorem a88745 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2218.g88745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88746 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2218.g88746 ⟨a88745, a88744, trivial, trivial, trivial⟩

theorem a88747 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2218.g88747 ⟨a88746, trivial⟩

theorem a88748 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88748 ⟨trivial, a88747, trivial⟩

theorem a88749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2218.g88749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88750 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2218.g88750 ⟨a88749, trivial, trivial⟩

theorem a88751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88751 ⟨trivial, a88750, trivial⟩

theorem a88752 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88752 ⟨trivial, a88751, trivial⟩

theorem a88753 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2218.g88753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88754 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2218.g88754 ⟨a88753, a88752, trivial, trivial⟩

theorem a88755 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2218.g88755 ⟨trivial, a88754, trivial⟩

theorem a88756 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2218.g88756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88757 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2218.g88757 ⟨a88756, trivial⟩

theorem a88758 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2218.g88758 ⟨trivial, a88757, trivial, trivial, trivial, trivial⟩

theorem a88759 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2218.g88759 ⟨a88758, a88755, a88748, trivial, a88740, trivial⟩

theorem a88760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2219.g88760 ⟨a88759, trivial, trivial⟩

theorem a88761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2219.g88761 ⟨a88760, a88738, trivial⟩

theorem a88762 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2219.g88762 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88763 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2219.g88763 ⟨a88762, trivial, trivial⟩

theorem a88764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2219.g88764 ⟨trivial, trivial, trivial, trivial⟩

theorem a88765 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2219.g88765 ⟨trivial, a88764, trivial⟩

theorem a88766 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2219.g88766 ⟨trivial, a88765, trivial, trivial⟩

theorem a88767 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2219.g88767 ⟨trivial, a88766, trivial⟩

theorem a88768 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2219.g88768 ⟨trivial, trivial, trivial⟩

theorem a88769 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2219.g88769 ⟨trivial, a88768, trivial, trivial, trivial⟩

theorem a88770 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2219.g88770 ⟨a88769, trivial⟩

theorem a88771 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2219.g88771 ⟨trivial, a88770, trivial⟩

theorem a88772 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2219.g88772 ⟨trivial, trivial, a88771, trivial, trivial, trivial, trivial⟩

theorem a88773 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2219.g88773 ⟨a88772, a88767, trivial, trivial, trivial, trivial⟩

theorem a88774 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2219.g88774 ⟨a88773, trivial, trivial, a88763, trivial⟩

theorem a88775 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2219.g88775 ⟨a88774, a88761, trivial⟩

theorem a88776 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2219.g88776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88777 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2219.g88777 ⟨a88776, trivial, trivial, trivial⟩

theorem a88778 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2219.g88778 ⟨a88777, trivial, trivial⟩

theorem a88779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2219.g88779 ⟨trivial, trivial, trivial⟩

theorem a88780 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2219.g88780 ⟨trivial, trivial, trivial⟩

theorem a88781 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2219.g88781 ⟨trivial, a88780, trivial⟩

theorem a88782 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2219.g88782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88783 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2219.g88783 ⟨a88782, a88781, trivial, trivial, a88779, trivial⟩

theorem a88784 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2219.g88784 ⟨a88783, a88778, trivial⟩

theorem a88785 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2219.g88785 ⟨trivial, trivial, trivial⟩

theorem a88786 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2219.g88786 ⟨trivial, a88785, trivial⟩

theorem a88787 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2219.g88787 ⟨trivial, trivial, trivial, trivial⟩

theorem a88788 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2219.g88788 ⟨trivial, trivial, trivial, trivial⟩

theorem a88789 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2219.g88789 ⟨trivial, a88788, trivial⟩

theorem a88790 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2219.g88790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88791 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2219.g88791 ⟨a88790, a88789, trivial, trivial, trivial, a88787, trivial⟩

theorem a88792 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2219.g88792 ⟨a88791, a88786, a88784, trivial⟩

theorem a88793 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2219.g88793 ⟨trivial, trivial, trivial⟩

theorem a88794 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2219.g88794 ⟨trivial, a88793, trivial⟩

theorem a88795 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2219.g88795 ⟨trivial, a88794, trivial, trivial, trivial⟩

theorem a88796 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2219.g88796 ⟨a88795, trivial, trivial⟩

theorem a88797 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2219.g88797 ⟨trivial, trivial, trivial, trivial⟩

theorem a88798 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2219.g88798 ⟨trivial, a88797, trivial⟩

theorem a88799 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2219.g88799 ⟨trivial, a88798, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
