module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0216
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0217
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0218
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0219
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0051
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0052
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0053

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a8640 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8640 ⟨trivial, a8639, trivial⟩

theorem a8641 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0216.g8641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8642 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0216.g8642 ⟨a8641, a8640, trivial, trivial, trivial⟩

theorem a8643 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8643 ⟨trivial, a8642, trivial⟩

theorem a8644 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0216.g8644 ⟨trivial, a8643, a8638, trivial⟩

theorem a8645 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0216.g8645 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8646 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0216.g8646 ⟨trivial, trivial, a8645, trivial⟩

theorem a8647 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0216.g8647 ⟨trivial, trivial, trivial⟩

theorem a8648 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0216.g8648 ⟨trivial, trivial, trivial⟩

theorem a8649 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0216.g8649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8650 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8650 ⟨trivial, a8649, trivial⟩

theorem a8651 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0216.g8651 ⟨trivial, trivial, trivial, trivial, trivial, a8650, trivial⟩

theorem a8652 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0216.g8652 ⟨a8651, a8648, a8647, trivial⟩

theorem a8653 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8653 ⟨trivial, a8652, trivial⟩

theorem a8654 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0216.g8654 ⟨trivial, trivial, trivial, trivial⟩

theorem a8655 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0216.g8655 ⟨trivial, a8654, trivial, trivial⟩

theorem a8656 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0216.g8656 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8657 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0216.g8657 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8658 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8658 ⟨trivial, a8657, trivial⟩

theorem a8659 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0216.g8659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8660 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0216.g8660 ⟨a8659, a8658, trivial, trivial, a8656, trivial, trivial, a8655, trivial⟩

theorem a8661 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0216.g8661 ⟨a8660, a8653, trivial, trivial, trivial⟩

theorem a8662 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8662 ⟨trivial, a8661, trivial⟩

theorem a8663 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0216.g8663 ⟨trivial, trivial, trivial, trivial⟩

theorem a8664 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8664 ⟨trivial, a8663, trivial⟩

theorem a8665 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0216.g8665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8666 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0216.g8666 ⟨a8665, a8664, trivial, trivial, trivial⟩

theorem a8667 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0216.g8667 ⟨trivial, trivial, trivial, trivial⟩

theorem a8668 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0216.g8668 ⟨trivial, trivial, trivial, trivial⟩

theorem a8669 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8669 ⟨trivial, a8668, trivial⟩

theorem a8670 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0216.g8670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8671 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0216.g8671 ⟨a8670, a8669, trivial, trivial, trivial, trivial⟩

theorem a8672 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8672 ⟨trivial, a8671, trivial⟩

theorem a8673 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0216.g8673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8674 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0216.g8674 ⟨a8673, a8672, trivial, a8667, trivial, trivial, trivial, a8666, trivial⟩

theorem a8675 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0216.g8675 ⟨a8674, a8662, a8646, a8644, a8636, trivial, a8634, trivial⟩

theorem a8676 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0216.g8676 ⟨a8675, a8626, a8548, trivial, trivial⟩

theorem a8677 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0216.g8677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8678 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0216.g8678 ⟨a8677, trivial, trivial, trivial⟩

theorem a8679 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0216.g8679 ⟨trivial, a8678, trivial⟩

theorem a8680 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0217.g8680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8681 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0217.g8681 ⟨a8680, a8679, trivial, trivial, trivial⟩

theorem a8682 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0217.g8682 ⟨trivial, a8681, trivial⟩

theorem a8683 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0217.g8683 ⟨a8682, a8676, trivial⟩

theorem a8684 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0217.g8684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8685 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0217.g8685 ⟨trivial, trivial, a8684, trivial⟩

theorem a8686 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0217.g8686 ⟨trivial, trivial, trivial, trivial⟩

theorem a8687 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0217.g8687 ⟨trivial, a8686, trivial, trivial⟩

theorem a8688 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0217.g8688 ⟨trivial, trivial, trivial, trivial⟩

theorem a8689 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0217.g8689 ⟨trivial, a8688, trivial⟩

theorem a8690 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0217.g8690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8691 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0217.g8691 ⟨a8690, a8689, trivial, trivial, trivial, trivial, trivial, a8687, trivial⟩

theorem a8692 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0217.g8692 ⟨a8691, trivial, trivial, trivial⟩

theorem a8693 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0217.g8693 ⟨trivial, a8692, trivial⟩

theorem a8694 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0217.g8694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8695 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0217.g8695 ⟨a8694, trivial, trivial, trivial⟩

theorem a8696 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0217.g8696 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8697 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0217.g8697 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8698 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0217.g8698 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8699 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0217.g8699 ⟨trivial, a8698, trivial⟩

theorem a8700 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0217.g8700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8701 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0217.g8701 ⟨a8700, a8699, trivial, a8697, a8696, trivial, trivial, a8695, trivial⟩

theorem a8702 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0217.g8702 ⟨a8701, a8693, a8685, trivial, trivial⟩

theorem a8703 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0217.g8703 ⟨trivial, trivial, trivial, trivial⟩

theorem a8704 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0217.g8704 ⟨trivial, trivial, a8703, trivial⟩

theorem a8705 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0217.g8705 ⟨trivial, trivial, trivial, trivial⟩

theorem a8706 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0217.g8706 ⟨trivial, a8705, trivial⟩

theorem a8707 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0217.g8707 ⟨trivial, a8706, a8704, trivial⟩

theorem a8708 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0217.g8708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8709 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0217.g8709 ⟨a8708, trivial, trivial, trivial⟩

theorem a8710 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0217.g8710 ⟨trivial, a8709, trivial⟩

theorem a8711 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0217.g8711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8712 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0217.g8712 ⟨a8711, a8710, trivial, trivial, trivial⟩

theorem a8713 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0217.g8713 ⟨trivial, trivial, trivial, trivial⟩

theorem a8714 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0217.g8714 ⟨a8713, trivial, a8712, trivial⟩

theorem a8715 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0217.g8715 ⟨trivial, trivial, trivial, trivial⟩

theorem a8716 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0217.g8716 ⟨trivial, trivial, a8715, trivial⟩

theorem a8717 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0217.g8717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8718 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0217.g8718 ⟨a8717, trivial, trivial, trivial⟩

theorem a8719 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0217.g8719 ⟨trivial, trivial, a8718, trivial⟩

theorem a8720 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0218.g8720 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8721 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0218.g8721 ⟨trivial, trivial, trivial, trivial⟩

theorem a8722 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0218.g8722 ⟨trivial, trivial, trivial, trivial⟩

theorem a8723 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0218.g8723 ⟨trivial, a8722, trivial⟩

theorem a8724 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0218.g8724 ⟨trivial, a8723, a8721, trivial⟩

theorem a8725 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0218.g8725 ⟨trivial, trivial, trivial, trivial⟩

theorem a8726 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0218.g8726 ⟨trivial, a8725, trivial, trivial⟩

theorem a8727 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0218.g8727 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8728 : GoodAt (mkPar 11 4) tab11 [1, 5, 3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0218.g8728 ⟨trivial, trivial, trivial⟩

theorem a8729 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0218.g8729 ⟨trivial, a8728, trivial, trivial⟩

theorem a8730 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0218.g8730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8731 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0218.g8731 ⟨trivial, a8730, trivial⟩

theorem a8732 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0218.g8732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8733 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 22 Block0218.g8733 ⟨a8732, a8731, a8729, trivial, a8727, trivial, trivial, a8726, trivial⟩

theorem a8734 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0218.g8734 ⟨a8733, a8724, a8720, trivial, trivial⟩

theorem a8735 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0218.g8735 ⟨trivial, a8734, trivial⟩

theorem a8736 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0218.g8736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8737 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0218.g8737 ⟨a8736, trivial, trivial, trivial, trivial⟩

theorem a8738 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0218.g8738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8739 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0218.g8739 ⟨trivial, trivial, trivial, trivial⟩

theorem a8740 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0218.g8740 ⟨trivial, a8739, trivial⟩

theorem a8741 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0218.g8741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8742 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0218.g8742 ⟨a8741, a8740, trivial, trivial, trivial, trivial⟩

theorem a8743 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0218.g8743 ⟨trivial, a8742, trivial⟩

theorem a8744 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0218.g8744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8745 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0218.g8745 ⟨a8744, a8743, trivial, trivial, a8738, trivial, trivial, a8737, trivial⟩

theorem a8746 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0218.g8746 ⟨a8745, a8735, a8719, a8716, trivial, trivial⟩

theorem a8747 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0218.g8747 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8748 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0218.g8748 ⟨trivial, a8747, trivial⟩

theorem a8749 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0218.g8749 ⟨a8748, a8746, trivial⟩

theorem a8750 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0218.g8750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8751 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0218.g8751 ⟨a8750, trivial, trivial, trivial, trivial⟩

theorem a8752 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0218.g8752 ⟨trivial, a8751, trivial⟩

theorem a8753 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0218.g8753 ⟨trivial, a8752, trivial, trivial, trivial, trivial⟩

theorem a8754 : GoodAt (mkPar 11 4) tab11 [3, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0218.g8754 ⟨trivial, trivial, trivial, trivial⟩

theorem a8755 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0218.g8755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8756 : GoodAt (mkPar 11 4) tab11 [4, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0218.g8756 ⟨trivial, trivial, a8755, trivial⟩

theorem a8757 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0218.g8757 ⟨trivial, trivial, trivial, trivial⟩

theorem a8758 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0218.g8758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8759 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0218.g8759 ⟨a8758, a8757, trivial, trivial, trivial, trivial⟩

theorem a8760 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8760 ⟨trivial, a8759, trivial⟩

theorem a8761 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0219.g8761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8762 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0219.g8762 ⟨a8761, a8760, trivial, trivial, trivial, trivial, trivial⟩

theorem a8763 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8763 ⟨trivial, a8762, trivial⟩

theorem a8764 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0219.g8764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8765 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0219.g8765 ⟨a8764, a8763, a8756, a8754, trivial, trivial, a8753, trivial⟩

theorem a8766 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0219.g8766 ⟨a8765, a8749, a8714, a8707, trivial, trivial, a8702, trivial⟩

theorem a8767 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0219.g8767 ⟨a8766, a8683, a8545, trivial, a8538, trivial⟩

theorem a8768 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0219.g8768 ⟨a8767, a8461, a8280, trivial⟩

theorem a8769 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0219.g8769 ⟨trivial, trivial, trivial, trivial⟩

theorem a8770 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8770 ⟨trivial, a8769, trivial⟩

theorem a8771 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0219.g8771 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8772 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0219.g8772 ⟨a8771, a8770, trivial, trivial, trivial⟩

theorem a8773 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0219.g8773 ⟨a8772, trivial, trivial⟩

theorem a8774 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0219.g8774 ⟨trivial, trivial, trivial⟩

theorem a8775 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0219.g8775 ⟨trivial, trivial, trivial, trivial⟩

theorem a8776 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0219.g8776 ⟨trivial, trivial, trivial, trivial⟩

theorem a8777 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8777 ⟨trivial, a8776, trivial⟩

theorem a8778 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0219.g8778 ⟨trivial, trivial, trivial, trivial⟩

theorem a8779 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0219.g8779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8778, trivial⟩

theorem a8780 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0219.g8780 ⟨a8779, a8777, trivial, trivial, trivial⟩

theorem a8781 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8781 ⟨trivial, a8780, trivial⟩

theorem a8782 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0219.g8782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8783 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8783 ⟨trivial, a8782, trivial⟩

theorem a8784 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0219.g8784 ⟨trivial, a8783, trivial, trivial, trivial, trivial, trivial⟩

theorem a8785 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0219.g8785 ⟨a8784, a8781, a8775, trivial, trivial, trivial⟩

theorem a8786 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0219.g8786 ⟨a8785, a8774, a8773, trivial⟩

theorem a8787 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0219.g8787 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8788 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0219.g8788 ⟨a8787, trivial, trivial, trivial⟩

theorem a8789 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0219.g8789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8790 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8790 ⟨trivial, a8789, trivial⟩

theorem a8791 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8791 ⟨trivial, a8790, trivial⟩

theorem a8792 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0219.g8792 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8793 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8793 ⟨trivial, a8792, trivial⟩

theorem a8794 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0219.g8794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8795 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0219.g8795 ⟨a8794, a8793, a8791, trivial, trivial, trivial⟩

theorem a8796 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0219.g8796 ⟨a8795, a8788, trivial⟩

theorem a8797 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0219.g8797 ⟨trivial, a8796, trivial⟩

theorem a8798 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0219.g8798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8799 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0219.g8799 ⟨a8798, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
