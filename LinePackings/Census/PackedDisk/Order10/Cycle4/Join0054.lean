module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0216
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0217
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0218
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0219
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0053

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a8640 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0216.g8640 ⟨trivial, a8639, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8641 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0216.g8641 ⟨a8640, a8637, a8633, trivial, trivial⟩

theorem a8642 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8642 ⟨trivial, a8641, trivial⟩

theorem a8643 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0216.g8643 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8644 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8644 ⟨trivial, a8643, trivial⟩

theorem a8645 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0216.g8645 ⟨trivial, a8644, trivial, trivial, trivial, trivial⟩

theorem a8646 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0216.g8646 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8647 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8647 ⟨trivial, a8646, trivial⟩

theorem a8648 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8648 ⟨trivial, a8647, trivial⟩

theorem a8649 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0216.g8649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8650 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8650 ⟨trivial, a8649, trivial⟩

theorem a8651 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0216.g8651 ⟨trivial, a8650, trivial, trivial, trivial, trivial⟩

theorem a8652 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8652 ⟨trivial, a8651, trivial⟩

theorem a8653 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0216.g8653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8654 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0216.g8654 ⟨a8653, a8652, a8648, trivial, trivial, trivial, a8645, trivial⟩

theorem a8655 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0216.g8655 ⟨a8654, a8642, a8632, trivial, trivial, a8625, trivial⟩

theorem a8656 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0216.g8656 ⟨a8655, a8613, a8596, trivial⟩

theorem a8657 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0216.g8657 ⟨trivial, trivial, trivial, trivial⟩

theorem a8658 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0216.g8658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8659 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0216.g8659 ⟨a8658, trivial, a8657, trivial⟩

theorem a8660 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8660 ⟨trivial, a8659, trivial⟩

theorem a8661 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0216.g8661 ⟨a8660, a8656, trivial⟩

theorem a8662 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0216.g8662 ⟨trivial, trivial, trivial, trivial⟩

theorem a8663 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0216.g8663 ⟨trivial, trivial, trivial, trivial⟩

theorem a8664 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0216.g8664 ⟨trivial, trivial, trivial, trivial⟩

theorem a8665 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8665 ⟨trivial, a8664, trivial⟩

theorem a8666 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0216.g8666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8667 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0216.g8667 ⟨a8666, a8665, trivial, trivial, trivial, trivial, a8663, trivial⟩

theorem a8668 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0216.g8668 ⟨a8667, a8662, trivial, trivial⟩

theorem a8669 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0216.g8669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8670 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0216.g8670 ⟨a8669, trivial, trivial, trivial⟩

theorem a8671 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8671 ⟨trivial, a8670, trivial⟩

theorem a8672 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0216.g8672 ⟨trivial, a8671, trivial, trivial, trivial⟩

theorem a8673 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0216.g8673 ⟨trivial, trivial, trivial, trivial⟩

theorem a8674 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0216.g8674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8675 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0216.g8675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a8674, trivial⟩

theorem a8676 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0216.g8676 ⟨a8675, a8673, trivial, trivial⟩

theorem a8677 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0216.g8677 ⟨trivial, a8676, trivial⟩

theorem a8678 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0216.g8678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8679 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0216.g8679 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8680 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0217.g8680 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8681 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8681 ⟨trivial, a8680, trivial⟩

theorem a8682 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0217.g8682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8683 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0217.g8683 ⟨a8682, a8681, trivial, a8679, trivial, trivial, trivial, a8678, trivial⟩

theorem a8684 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0217.g8684 ⟨a8683, a8677, a8672, a8668, trivial⟩

theorem a8685 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8685 ⟨trivial, trivial, trivial, trivial⟩

theorem a8686 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8686 ⟨trivial, trivial, trivial, trivial⟩

theorem a8687 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8687 ⟨trivial, a8686, trivial⟩

theorem a8688 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0217.g8688 ⟨trivial, a8687, a8685, trivial⟩

theorem a8689 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8689 ⟨trivial, trivial, trivial, trivial⟩

theorem a8690 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0217.g8690 ⟨a8689, trivial, a8688, trivial⟩

theorem a8691 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8691 ⟨trivial, trivial, trivial, trivial⟩

theorem a8692 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8692 ⟨trivial, trivial, trivial, trivial⟩

theorem a8693 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0217.g8693 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8694 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0217.g8694 ⟨trivial, trivial, trivial, trivial, trivial, a8693, trivial⟩

theorem a8695 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0217.g8695 ⟨a8694, trivial, a8692, trivial⟩

theorem a8696 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8696 ⟨trivial, a8695, trivial⟩

theorem a8697 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8697 ⟨trivial, trivial, trivial, trivial⟩

theorem a8698 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0217.g8698 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8699 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8699 ⟨trivial, a8698, trivial⟩

theorem a8700 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0217.g8700 ⟨trivial, a8699, trivial, trivial, trivial, trivial, a8697, trivial⟩

theorem a8701 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0217.g8701 ⟨a8700, a8696, a8691, trivial, trivial⟩

theorem a8702 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8702 ⟨trivial, trivial, trivial, trivial⟩

theorem a8703 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0217.g8703 ⟨trivial, trivial, a8702, trivial⟩

theorem a8704 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8704 ⟨trivial, trivial, trivial, trivial⟩

theorem a8705 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0217.g8705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8706 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0217.g8706 ⟨a8705, trivial, a8704, trivial⟩

theorem a8707 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8707 ⟨trivial, a8706, trivial⟩

theorem a8708 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0217.g8708 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8709 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0217.g8709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8710 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8710 ⟨trivial, a8709, trivial⟩

theorem a8711 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0217.g8711 ⟨trivial, a8710, trivial, trivial, trivial, trivial, trivial, a8708, trivial⟩

theorem a8712 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0217.g8712 ⟨a8711, a8707, a8703, trivial, trivial⟩

theorem a8713 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8713 ⟨trivial, a8712, trivial⟩

theorem a8714 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0217.g8714 ⟨trivial, trivial, trivial, trivial⟩

theorem a8715 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8715 ⟨trivial, a8714, trivial⟩

theorem a8716 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0217.g8716 ⟨trivial, a8715, trivial, trivial, trivial, trivial⟩

theorem a8717 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0217.g8717 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8718 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0217.g8718 ⟨trivial, a8717, trivial⟩

theorem a8719 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0217.g8719 ⟨trivial, a8718, trivial, trivial, trivial, trivial⟩

theorem a8720 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8720 ⟨trivial, a8719, trivial⟩

theorem a8721 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0218.g8721 ⟨trivial, a8720, trivial, trivial, trivial, trivial, a8716, trivial⟩

theorem a8722 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0218.g8722 ⟨a8721, a8713, trivial, a8701, trivial⟩

theorem a8723 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0218.g8723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8724 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8724 ⟨trivial, a8723, trivial⟩

theorem a8725 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0218.g8725 ⟨a8724, a8722, trivial⟩

theorem a8726 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0218.g8726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8727 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0218.g8727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8728 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8728 ⟨trivial, a8727, trivial⟩

theorem a8729 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0218.g8729 ⟨trivial, a8728, trivial, trivial, a8726, trivial⟩

theorem a8730 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0218.g8730 ⟨trivial, trivial, trivial, trivial⟩

theorem a8731 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0218.g8731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8732 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0218.g8732 ⟨trivial, trivial, a8731, trivial⟩

theorem a8733 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0218.g8733 ⟨trivial, trivial, trivial, trivial⟩

theorem a8734 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8734 ⟨trivial, a8733, trivial⟩

theorem a8735 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0218.g8735 ⟨trivial, a8734, trivial, trivial, trivial, trivial⟩

theorem a8736 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0218.g8736 ⟨trivial, trivial, trivial, trivial⟩

theorem a8737 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8737 ⟨trivial, a8736, trivial⟩

theorem a8738 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0218.g8738 ⟨trivial, a8737, trivial, trivial, trivial, trivial⟩

theorem a8739 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8739 ⟨trivial, a8738, trivial⟩

theorem a8740 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0218.g8740 ⟨trivial, a8739, trivial, trivial, a8735, trivial⟩

theorem a8741 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8741 ⟨trivial, a8740, trivial⟩

theorem a8742 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0218.g8742 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8743 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0218.g8743 ⟨a8742, trivial⟩

theorem a8744 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block0218.g8744 ⟨a8743, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8745 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0218.g8745 ⟨a8744, a8741, a8732, a8730, trivial, trivial, a8729, trivial⟩

theorem a8746 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0218.g8746 ⟨a8745, a8725, a8690, trivial, trivial, a8684, trivial⟩

theorem a8747 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0218.g8747 ⟨a8746, a8661, a8569, trivial⟩

theorem a8748 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0218.g8748 ⟨trivial, trivial, trivial⟩

theorem a8749 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0218.g8749 ⟨trivial, trivial, trivial, trivial⟩

theorem a8750 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8750 ⟨trivial, a8749, trivial⟩

theorem a8751 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0218.g8751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8752 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0218.g8752 ⟨a8751, a8750, a8748, trivial⟩

theorem a8753 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0218.g8753 ⟨trivial, trivial, trivial, trivial⟩

theorem a8754 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0218.g8754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8755 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0218.g8755 ⟨a8754, trivial, a8753, trivial⟩

theorem a8756 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8756 ⟨trivial, a8755, trivial⟩

theorem a8757 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0218.g8757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8758 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0218.g8758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8759 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0218.g8759 ⟨trivial, a8758, trivial⟩

theorem a8760 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0219.g8760 ⟨trivial, a8759, trivial, trivial, trivial, a8757, trivial⟩

theorem a8761 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0219.g8761 ⟨a8760, a8756, a8752, trivial⟩

theorem a8762 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8762 ⟨trivial, a8761, trivial⟩

theorem a8763 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0219.g8763 ⟨a8762, a8747, trivial⟩

theorem a8764 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0219.g8764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8765 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0219.g8765 ⟨trivial, trivial, trivial, a8764, trivial⟩

theorem a8766 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8766 ⟨trivial, a8765, trivial⟩

theorem a8767 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0219.g8767 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8768 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0219.g8768 ⟨a8767, a8766, trivial, trivial, trivial, trivial⟩

theorem a8769 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0219.g8769 ⟨a8768, trivial, trivial⟩

theorem a8770 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0219.g8770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8771 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8771 ⟨trivial, a8770, trivial⟩

theorem a8772 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8772 ⟨trivial, a8771, trivial⟩

theorem a8773 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0219.g8773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8774 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0219.g8774 ⟨a8773, a8772, trivial, trivial⟩

theorem a8775 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8775 ⟨trivial, a8774, trivial⟩

theorem a8776 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0219.g8776 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8777 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8777 ⟨trivial, a8776, trivial⟩

theorem a8778 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0219.g8778 ⟨trivial, a8777, trivial, trivial, trivial, trivial⟩

theorem a8779 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0219.g8779 ⟨a8778, a8775, a8769, trivial⟩

theorem a8780 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0219.g8780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8781 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0219.g8781 ⟨a8780, trivial, trivial⟩

theorem a8782 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8782 ⟨trivial, a8781, trivial⟩

theorem a8783 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0219.g8783 ⟨trivial, trivial, a8782, trivial⟩

theorem a8784 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0219.g8784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8785 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0219.g8785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8786 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0219.g8786 ⟨a8785, trivial, trivial, trivial, trivial⟩

theorem a8787 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8787 ⟨trivial, a8786, trivial⟩

theorem a8788 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0219.g8788 ⟨trivial, a8787, a8784, trivial⟩

theorem a8789 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0219.g8789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8790 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0219.g8790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8791 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8791 ⟨trivial, a8790, trivial⟩

theorem a8792 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0219.g8792 ⟨trivial, a8791, trivial, trivial⟩

theorem a8793 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0219.g8793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8794 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8794 ⟨trivial, a8793, trivial⟩

theorem a8795 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0219.g8795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8796 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0219.g8796 ⟨a8795, a8794, a8792, trivial, trivial, trivial, a8789, trivial⟩

theorem a8797 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0219.g8797 ⟨a8796, a8788, trivial, trivial⟩

theorem a8798 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0219.g8798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8799 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0219.g8799 ⟨trivial, a8798, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
