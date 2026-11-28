module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1440
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1441
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1442
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1443
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0358
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0359

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a57600 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1440.g57600 ⟨trivial, trivial, trivial, trivial, a57599, trivial⟩

theorem a57601 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1440.g57601 ⟨trivial, trivial, trivial, trivial⟩

theorem a57602 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1440.g57602 ⟨trivial, trivial, trivial, trivial⟩

theorem a57603 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1440.g57603 ⟨trivial, a57602, a57601, trivial⟩

theorem a57604 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1440.g57604 ⟨trivial, a57603, trivial⟩

theorem a57605 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1440.g57605 ⟨trivial, a57604, trivial, trivial, trivial, trivial⟩

theorem a57606 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1440.g57606 ⟨trivial, trivial, trivial, trivial⟩

theorem a57607 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1440.g57607 ⟨trivial, a57606, trivial⟩

theorem a57608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1440.g57608 ⟨trivial, a57607, trivial, trivial, trivial, trivial⟩

theorem a57609 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1440.g57609 ⟨trivial, a57608, trivial⟩

theorem a57610 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1440.g57610 ⟨trivial, a57609, trivial, a57605, trivial⟩

theorem a57611 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1440.g57611 ⟨a57610, trivial⟩

theorem a57612 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1440.g57612 ⟨trivial, a57611, trivial, trivial, trivial, trivial, a57600, trivial⟩

theorem a57613 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1440.g57613 ⟨a57612, a57595, trivial, trivial, trivial, trivial, a57558, trivial⟩

theorem a57614 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1440.g57614 ⟨a57613, a57541, a57465, trivial, trivial, a57454, trivial⟩

theorem a57615 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1440.g57615 ⟨a57614, trivial, trivial, a57430, trivial⟩

theorem a57616 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1440.g57616 ⟨a57615, trivial, trivial⟩

theorem a57617 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1440.g57617 ⟨trivial, trivial, trivial⟩

theorem a57618 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1440.g57618 ⟨trivial, a57617, trivial⟩

theorem a57619 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1440.g57619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57620 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1440.g57620 ⟨a57619, a57618, trivial, trivial, trivial⟩

theorem a57621 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1440.g57621 ⟨a57620, trivial, trivial⟩

theorem a57622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1440.g57622 ⟨trivial, a57621, trivial⟩

theorem a57623 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1440.g57623 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57624 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1440.g57624 ⟨a57623, a57622, trivial⟩

theorem a57625 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1440.g57625 ⟨trivial, trivial, trivial, trivial⟩

theorem a57626 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1440.g57626 ⟨trivial, trivial, trivial⟩

theorem a57627 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1440.g57627 ⟨trivial, a57626, trivial⟩

theorem a57628 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1440.g57628 ⟨trivial, trivial, trivial, trivial⟩

theorem a57629 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1440.g57629 ⟨trivial, a57628, trivial⟩

theorem a57630 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1440.g57630 ⟨trivial, a57629, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57631 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1440.g57631 ⟨a57630, a57627, trivial, trivial, trivial, trivial, a57625, trivial⟩

theorem a57632 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1440.g57632 ⟨a57631, trivial, trivial, a57624, trivial⟩

theorem a57633 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1440.g57633 ⟨a57632, trivial, trivial⟩

theorem a57634 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1440.g57634 ⟨trivial, trivial, trivial, trivial⟩

theorem a57635 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1440.g57635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57636 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1440.g57636 ⟨a57635, trivial, trivial, trivial, a57634, trivial⟩

theorem a57637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1440.g57637 ⟨a57636, a57633, trivial⟩

theorem a57638 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1440.g57638 ⟨trivial, a57637, trivial⟩

theorem a57639 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1440.g57639 ⟨trivial, trivial, trivial⟩

theorem a57640 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1441.g57640 ⟨trivial, trivial, trivial, a57639, trivial⟩

theorem a57641 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1441.g57641 ⟨a57640, trivial, trivial⟩

theorem a57642 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1441.g57642 ⟨trivial, trivial, a57641, trivial⟩

theorem a57643 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1441.g57643 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57644 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1441.g57644 ⟨a57643, trivial, trivial⟩

theorem a57645 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57645 ⟨trivial, a57644, trivial⟩

theorem a57646 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57646 ⟨trivial, a57645, trivial⟩

theorem a57647 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1441.g57647 ⟨trivial, trivial, trivial⟩

theorem a57648 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57648 ⟨trivial, a57647, trivial⟩

theorem a57649 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1441.g57649 ⟨trivial, trivial, trivial⟩

theorem a57650 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1441.g57650 ⟨trivial, a57649, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57651 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1441.g57651 ⟨a57650, a57648, trivial, trivial, a57646, trivial⟩

theorem a57652 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1441.g57652 ⟨a57651, trivial, trivial⟩

theorem a57653 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1441.g57653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57654 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1441.g57654 ⟨a57653, trivial, a57652, trivial⟩

theorem a57655 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57655 ⟨trivial, a57654, trivial⟩

theorem a57656 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1441.g57656 ⟨trivial, trivial, trivial, trivial⟩

theorem a57657 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1441.g57657 ⟨trivial, trivial, trivial, a57656, trivial⟩

theorem a57658 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1441.g57658 ⟨trivial, trivial, trivial, trivial⟩

theorem a57659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57659 ⟨trivial, a57658, trivial⟩

theorem a57660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1441.g57660 ⟨a57659, trivial⟩

theorem a57661 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1441.g57661 ⟨trivial, a57660, trivial, trivial⟩

theorem a57662 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57662 ⟨trivial, a57661, trivial⟩

theorem a57663 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57663 ⟨trivial, a57662, trivial⟩

theorem a57664 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1441.g57664 ⟨trivial, trivial, trivial⟩

theorem a57665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57665 ⟨trivial, a57664, trivial⟩

theorem a57666 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1441.g57666 ⟨trivial, a57665, trivial, trivial⟩

theorem a57667 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57667 ⟨trivial, a57666, trivial⟩

theorem a57668 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57668 ⟨trivial, a57667, trivial⟩

theorem a57669 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1441.g57669 ⟨trivial, a57668, trivial, trivial⟩

theorem a57670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1441.g57670 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57671 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1441.g57671 ⟨a57670, trivial, trivial⟩

theorem a57672 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57672 ⟨trivial, a57671, trivial⟩

theorem a57673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57673 ⟨trivial, a57672, trivial⟩

theorem a57674 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57674 ⟨trivial, a57673, trivial⟩

theorem a57675 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1441.g57675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57676 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1441.g57676 ⟨a57675, a57674, trivial, trivial⟩

theorem a57677 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1441.g57677 ⟨trivial, trivial, trivial, a57676, trivial⟩

theorem a57678 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1441.g57678 ⟨trivial, a57677, trivial⟩

theorem a57679 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1441.g57679 ⟨trivial, trivial, trivial, trivial⟩

theorem a57680 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1442.g57680 ⟨trivial, a57679, trivial⟩

theorem a57681 : GoodAt (mkPar 12 5) tab12 [6, 8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1442.g57681 ⟨trivial, a57680, trivial, trivial⟩

theorem a57682 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1442.g57682 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57683 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1442.g57683 ⟨trivial, trivial, trivial, trivial, a57682, trivial⟩

theorem a57684 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1442.g57684 ⟨trivial, a57683, trivial⟩

theorem a57685 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 10 703 Block1442.g57685 ⟨trivial, a57684, trivial, a57681, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57686 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 78 Block1442.g57686 ⟨a57685, a57678, trivial, a57669, a57663, trivial, trivial, trivial, a57657, trivial⟩

theorem a57687 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1442.g57687 ⟨a57686, a57655, trivial, trivial, trivial, a57642, trivial⟩

theorem a57688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1442.g57688 ⟨a57687, a57638, trivial, trivial⟩

theorem a57689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1442.g57689 ⟨trivial, trivial, trivial⟩

theorem a57690 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1442.g57690 ⟨trivial, trivial, trivial, trivial, a57689, trivial⟩

theorem a57691 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1442.g57691 ⟨a57690, trivial, trivial⟩

theorem a57692 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1442.g57692 ⟨trivial, trivial, a57691, trivial⟩

theorem a57693 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1442.g57693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57694 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1442.g57694 ⟨a57693, trivial, trivial, trivial, trivial⟩

theorem a57695 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1442.g57695 ⟨a57694, trivial, trivial⟩

theorem a57696 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1442.g57696 ⟨trivial, a57695, trivial⟩

theorem a57697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1442.g57697 ⟨trivial, trivial, trivial, trivial⟩

theorem a57698 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1442.g57698 ⟨trivial, trivial, trivial⟩

theorem a57699 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1442.g57699 ⟨trivial, a57698, trivial⟩

theorem a57700 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1442.g57700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57701 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1442.g57701 ⟨a57700, a57699, trivial, trivial, a57697, trivial⟩

theorem a57702 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1442.g57702 ⟨a57701, a57696, trivial⟩

theorem a57703 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1442.g57703 ⟨trivial, a57702, trivial⟩

theorem a57704 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1442.g57704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57705 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1442.g57705 ⟨a57704, trivial, trivial⟩

theorem a57706 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1442.g57706 ⟨trivial, trivial, trivial, trivial⟩

theorem a57707 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1442.g57707 ⟨trivial, a57706, trivial⟩

theorem a57708 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1442.g57708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57709 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1442.g57709 ⟨a57708, a57707, trivial, trivial, trivial, a57705, trivial⟩

theorem a57710 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1442.g57710 ⟨a57709, a57703, trivial, trivial⟩

theorem a57711 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1442.g57711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57712 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1442.g57712 ⟨trivial, trivial, trivial, trivial, a57711, trivial⟩

theorem a57713 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1442.g57713 ⟨a57712, a57710, trivial⟩

theorem a57714 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1442.g57714 ⟨trivial, a57713, trivial⟩

theorem a57715 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1442.g57715 ⟨trivial, trivial, trivial, trivial⟩

theorem a57716 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1442.g57716 ⟨trivial, trivial, trivial, a57715, trivial⟩

theorem a57717 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1442.g57717 ⟨trivial, trivial, trivial⟩

theorem a57718 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1442.g57718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57719 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1442.g57719 ⟨a57718, a57717, trivial⟩

theorem a57720 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57720 ⟨trivial, a57719, trivial⟩

theorem a57721 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1443.g57721 ⟨trivial, a57720, trivial, trivial, trivial⟩

theorem a57722 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1443.g57722 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57723 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57723 ⟨trivial, a57722, trivial⟩

theorem a57724 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1443.g57724 ⟨trivial, a57723, a57721, trivial⟩

theorem a57725 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57725 ⟨trivial, a57724, trivial⟩

theorem a57726 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1443.g57726 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57727 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1443.g57727 ⟨trivial, trivial, trivial, a57726, trivial⟩

theorem a57728 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57728 ⟨trivial, a57727, trivial⟩

theorem a57729 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1443.g57729 ⟨trivial, a57728, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57730 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1443.g57730 ⟨a57729, a57725, trivial, trivial, trivial, trivial, trivial, a57716, trivial⟩

theorem a57731 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1443.g57731 ⟨a57730, a57714, trivial, trivial, a57692, trivial⟩

theorem a57732 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1443.g57732 ⟨a57731, trivial, trivial⟩

theorem a57733 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1443.g57733 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57734 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1443.g57734 ⟨a57733, trivial, trivial⟩

theorem a57735 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57735 ⟨trivial, a57734, trivial⟩

theorem a57736 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1443.g57736 ⟨a57735, a57732, trivial⟩

theorem a57737 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1443.g57737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1443.g57738 ⟨a57737, trivial, trivial⟩

theorem a57739 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57739 ⟨trivial, a57738, trivial⟩

theorem a57740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57740 ⟨trivial, a57739, trivial⟩

theorem a57741 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1443.g57741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57742 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1443.g57742 ⟨a57741, trivial, trivial, trivial, a57740, trivial⟩

theorem a57743 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1443.g57743 ⟨a57742, trivial, trivial⟩

theorem a57744 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1443.g57744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57745 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1443.g57745 ⟨a57744, trivial, a57743, trivial⟩

theorem a57746 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57746 ⟨trivial, a57745, trivial⟩

theorem a57747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1443.g57747 ⟨trivial, trivial, trivial⟩

theorem a57748 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57748 ⟨trivial, a57747, trivial⟩

theorem a57749 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1443.g57749 ⟨trivial, a57748, trivial, trivial⟩

theorem a57750 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1443.g57750 ⟨trivial, trivial, trivial, a57749, trivial⟩

theorem a57751 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57751 ⟨trivial, a57750, trivial⟩

theorem a57752 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1443.g57752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57753 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 31 Block1443.g57753 ⟨a57752, a57751, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57754 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1443.g57754 ⟨a57753, a57746, trivial, trivial, trivial⟩

theorem a57755 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1443.g57755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57756 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1443.g57756 ⟨a57755, trivial, trivial⟩

theorem a57757 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57757 ⟨trivial, a57756, trivial⟩

theorem a57758 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1443.g57758 ⟨trivial, a57757, trivial⟩

theorem a57759 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1443.g57759 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
