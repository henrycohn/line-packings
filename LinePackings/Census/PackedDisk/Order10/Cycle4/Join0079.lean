module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0316
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0317
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0318
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0319
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0078

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a12640 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0316.g12640 ⟨trivial, trivial, trivial, trivial⟩

theorem a12641 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12641 ⟨trivial, a12640, trivial⟩

theorem a12642 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0316.g12642 ⟨trivial, a12641, trivial, a12639, trivial⟩

theorem a12643 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0316.g12643 ⟨trivial, trivial, trivial, trivial⟩

theorem a12644 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0316.g12644 ⟨trivial, trivial, a12643, trivial, trivial⟩

theorem a12645 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0316.g12645 ⟨trivial, trivial, trivial, trivial⟩

theorem a12646 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0316.g12646 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12647 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12647 ⟨trivial, a12646, trivial⟩

theorem a12648 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0316.g12648 ⟨trivial, a12647, trivial, trivial, trivial⟩

theorem a12649 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0316.g12649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12650 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12650 ⟨trivial, a12649, trivial⟩

theorem a12651 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0316.g12651 ⟨trivial, a12650, a12648, trivial⟩

theorem a12652 : GoodAt (mkPar 10 4) tab10 [1, 5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12652 ⟨trivial, a12651, trivial⟩

theorem a12653 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0316.g12653 ⟨trivial, a12652, a12645, trivial⟩

theorem a12654 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0316.g12654 ⟨trivial, trivial, trivial, trivial⟩

theorem a12655 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12655 ⟨trivial, a12654, trivial⟩

theorem a12656 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0316.g12656 ⟨trivial, a12655, trivial, trivial⟩

theorem a12657 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0316.g12657 ⟨trivial, trivial, trivial, trivial⟩

theorem a12658 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12658 ⟨trivial, a12657, trivial⟩

theorem a12659 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0316.g12659 ⟨trivial, a12658, trivial, a12656, trivial⟩

theorem a12660 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12660 ⟨trivial, a12659, trivial⟩

theorem a12661 : GoodAt (mkPar 10 4) tab10 [5, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0316.g12661 ⟨trivial, trivial, trivial⟩

theorem a12662 : GoodAt (mkPar 10 4) tab10 [7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0316.g12662 ⟨trivial, a12661, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12663 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block0316.g12663 ⟨a12662, a12660, a12653, trivial, a12644, trivial, trivial, a12642, trivial⟩

theorem a12664 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0316.g12664 ⟨a12663, a12636, a12621, trivial, trivial, a12609, trivial⟩

theorem a12665 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0316.g12665 ⟨a12664, a12596, a12572, trivial⟩

theorem a12666 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0316.g12666 ⟨trivial, trivial, trivial, trivial⟩

theorem a12667 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0316.g12667 ⟨a12666, trivial⟩

theorem a12668 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12668 ⟨trivial, a12667, trivial⟩

theorem a12669 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0316.g12669 ⟨trivial, trivial, trivial⟩

theorem a12670 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0316.g12670 ⟨a12669, trivial⟩

theorem a12671 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0316.g12671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12672 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0316.g12672 ⟨a12671, a12670, a12668, trivial⟩

theorem a12673 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0316.g12673 ⟨trivial, a12672, trivial⟩

theorem a12674 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0316.g12674 ⟨a12673, a12665, trivial⟩

theorem a12675 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0316.g12675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12676 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0316.g12676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12677 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0316.g12677 ⟨a12676, a12675, trivial, trivial⟩

theorem a12678 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0316.g12678 ⟨a12677, trivial⟩

theorem a12679 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0316.g12679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12680 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0317.g12680 ⟨a12679, trivial, trivial, trivial, trivial, trivial⟩

theorem a12681 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0317.g12681 ⟨a12680, a12678, trivial⟩

theorem a12682 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0317.g12682 ⟨trivial, trivial, trivial⟩

theorem a12683 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0317.g12683 ⟨trivial, a12682, trivial⟩

theorem a12684 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0317.g12684 ⟨trivial, trivial, trivial, trivial⟩

theorem a12685 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0317.g12685 ⟨trivial, a12684, trivial⟩

theorem a12686 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0317.g12686 ⟨trivial, a12685, trivial⟩

theorem a12687 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0317.g12687 ⟨trivial, a12686, trivial⟩

theorem a12688 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0317.g12688 ⟨trivial, a12687, trivial, a12683, trivial⟩

theorem a12689 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0317.g12689 ⟨trivial, trivial, trivial, trivial⟩

theorem a12690 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0317.g12690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12691 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0317.g12691 ⟨a12690, trivial, a12689, trivial⟩

theorem a12692 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0317.g12692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12693 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0317.g12693 ⟨a12692, a12691, trivial⟩

theorem a12694 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0317.g12694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12695 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block0317.g12695 ⟨a12694, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12696 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0317.g12696 ⟨a12695, a12693, trivial⟩

theorem a12697 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0317.g12697 ⟨trivial, a12696, trivial⟩

theorem a12698 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0317.g12698 ⟨trivial, trivial, trivial⟩

theorem a12699 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0317.g12699 ⟨trivial, trivial, a12698, trivial⟩

theorem a12700 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0317.g12700 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12701 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0317.g12701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12702 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0317.g12702 ⟨trivial, trivial, trivial⟩

theorem a12703 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0317.g12703 ⟨trivial, trivial, a12702, trivial⟩

theorem a12704 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0317.g12704 ⟨trivial, a12703, trivial⟩

theorem a12705 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0317.g12705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12706 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block0317.g12706 ⟨a12705, a12704, trivial, a12701, a12700, trivial, trivial, a12699, trivial⟩

theorem a12707 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0317.g12707 ⟨a12706, a12697, a12688, a12681, trivial⟩

theorem a12708 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0317.g12708 ⟨trivial, trivial, trivial, trivial⟩

theorem a12709 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block0317.g12709 ⟨trivial, trivial, trivial, a12708, trivial, trivial⟩

theorem a12710 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0317.g12710 ⟨trivial, trivial, trivial⟩

theorem a12711 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0317.g12711 ⟨trivial, trivial, trivial⟩

theorem a12712 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0317.g12712 ⟨trivial, a12711, trivial⟩

theorem a12713 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0317.g12713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12714 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0317.g12714 ⟨a12713, a12712, a12710, trivial⟩

theorem a12715 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0317.g12715 ⟨trivial, trivial, a12714, trivial⟩

theorem a12716 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0317.g12716 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12717 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0317.g12717 ⟨trivial, a12716, trivial⟩

theorem a12718 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0317.g12718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12719 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0317.g12719 ⟨a12718, a12717, trivial, trivial, trivial⟩

theorem a12720 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0318.g12720 ⟨a12719, trivial⟩

theorem a12721 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0318.g12721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12722 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0318.g12722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12723 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0318.g12723 ⟨a12722, a12721, trivial⟩

theorem a12724 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0318.g12724 ⟨trivial, a12723, trivial⟩

theorem a12725 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0318.g12725 ⟨trivial, trivial, trivial, trivial⟩

theorem a12726 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0318.g12726 ⟨trivial, a12725, trivial⟩

theorem a12727 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0318.g12727 ⟨trivial, a12726, trivial, trivial, trivial, trivial⟩

theorem a12728 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0318.g12728 ⟨a12727, a12724, a12720, trivial⟩

theorem a12729 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0318.g12729 ⟨trivial, trivial, trivial⟩

theorem a12730 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0318.g12730 ⟨trivial, trivial, a12729, trivial⟩

theorem a12731 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0318.g12731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12732 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0318.g12732 ⟨a12731, trivial, trivial, trivial⟩

theorem a12733 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0318.g12733 ⟨trivial, trivial, trivial, trivial⟩

theorem a12734 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0318.g12734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12735 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 23 Block0318.g12735 ⟨a12734, trivial, a12733, trivial, trivial, trivial, trivial⟩

theorem a12736 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0318.g12736 ⟨a12735, a12732, trivial⟩

theorem a12737 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0318.g12737 ⟨trivial, trivial, trivial⟩

theorem a12738 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0318.g12738 ⟨trivial, a12737, trivial⟩

theorem a12739 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0318.g12739 ⟨trivial, trivial, trivial, trivial⟩

theorem a12740 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0318.g12740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12741 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0318.g12741 ⟨a12740, trivial, trivial, trivial, trivial, a12739, trivial⟩

theorem a12742 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0318.g12742 ⟨a12741, a12738, a12736, trivial⟩

theorem a12743 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0318.g12743 ⟨trivial, a12742, trivial⟩

theorem a12744 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0318.g12744 ⟨trivial, trivial, trivial⟩

theorem a12745 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0318.g12745 ⟨trivial, trivial, trivial, a12744, trivial⟩

theorem a12746 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0318.g12746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12747 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0318.g12747 ⟨trivial, a12746, trivial⟩

theorem a12748 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0318.g12748 ⟨trivial, a12747, trivial, trivial⟩

theorem a12749 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0318.g12749 ⟨trivial, trivial, trivial, trivial⟩

theorem a12750 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0318.g12750 ⟨trivial, a12749, trivial⟩

theorem a12751 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0318.g12751 ⟨trivial, a12750, trivial, a12748, trivial⟩

theorem a12752 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0318.g12752 ⟨trivial, a12751, trivial⟩

theorem a12753 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0318.g12753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12754 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0318.g12754 ⟨a12753, a12752, trivial, trivial, trivial, trivial, a12745, trivial⟩

theorem a12755 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0318.g12755 ⟨a12754, a12743, a12730, a12728, trivial⟩

theorem a12756 : GoodAt (mkPar 10 4) tab10 [0, 1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0318.g12756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12757 : GoodAt (mkPar 10 4) tab10 [1, 6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0318.g12757 ⟨trivial, a12756, trivial⟩

theorem a12758 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0318.g12758 ⟨a12757, a12755, trivial⟩

theorem a12759 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0318.g12759 ⟨trivial, trivial, trivial⟩

theorem a12760 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0319.g12760 ⟨trivial, a12759, trivial⟩

theorem a12761 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0319.g12761 ⟨trivial, a12760, trivial, trivial⟩

theorem a12762 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0319.g12762 ⟨trivial, trivial, trivial, trivial⟩

theorem a12763 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0319.g12763 ⟨trivial, a12762, trivial⟩

theorem a12764 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0319.g12764 ⟨trivial, trivial, a12763, trivial⟩

theorem a12765 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0319.g12765 ⟨trivial, a12764, trivial⟩

theorem a12766 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0319.g12766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12767 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0319.g12767 ⟨a12766, a12765, trivial, trivial, a12761, trivial⟩

theorem a12768 : GoodAt (mkPar 10 4) tab10 [4, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0319.g12768 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12769 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0319.g12769 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12770 : GoodAt (mkPar 10 4) tab10 [6, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0319.g12770 ⟨trivial, trivial, a12769, trivial⟩

theorem a12771 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0319.g12771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12772 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0319.g12772 ⟨trivial, trivial, trivial⟩

theorem a12773 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0319.g12773 ⟨trivial, trivial, trivial, a12772, trivial⟩

theorem a12774 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0319.g12774 ⟨trivial, a12773, trivial⟩

theorem a12775 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0319.g12775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12776 : GoodAt (mkPar 10 4) tab10 [0, 7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0319.g12776 ⟨a12775, a12774, trivial, trivial, a12771, trivial⟩

theorem a12777 : GoodAt (mkPar 10 4) tab10 [7, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0319.g12777 ⟨trivial, a12776, trivial⟩

theorem a12778 : GoodAt (mkPar 10 4) tab10 [0, 7, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0319.g12778 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12779 : GoodAt (mkPar 10 4) tab10 [7, 8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0319.g12779 ⟨a12778, trivial⟩

theorem a12780 : GoodAt (mkPar 10 4) tab10 [8, 7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 127 Block0319.g12780 ⟨a12779, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12781 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 46 Block0319.g12781 ⟨a12780, a12777, a12770, trivial, a12768, trivial, trivial, trivial, a12767, trivial⟩

theorem a12782 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block0319.g12782 ⟨a12781, a12758, a12715, trivial, a12709, trivial, trivial, a12707, trivial⟩

theorem a12783 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0319.g12783 ⟨a12782, a12674, a12529, a12517, trivial⟩

theorem a12784 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0319.g12784 ⟨trivial, trivial, trivial, trivial⟩

theorem a12785 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0319.g12785 ⟨trivial, a12784, trivial⟩

theorem a12786 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0319.g12786 ⟨a12785, trivial⟩

theorem a12787 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0319.g12787 ⟨a12786, trivial⟩

theorem a12788 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0319.g12788 ⟨trivial, trivial, trivial⟩

theorem a12789 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0319.g12789 ⟨trivial, trivial, trivial, trivial⟩

theorem a12790 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0319.g12790 ⟨trivial, a12789, trivial⟩

theorem a12791 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0319.g12791 ⟨a12790, trivial⟩

theorem a12792 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0319.g12792 ⟨trivial, a12791, a12788, trivial⟩

theorem a12793 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0319.g12793 ⟨a12792, a12787, trivial⟩

theorem a12794 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0319.g12794 ⟨trivial, trivial, trivial⟩

theorem a12795 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0319.g12795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12796 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0319.g12796 ⟨a12795, a12794, trivial, trivial⟩

theorem a12797 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0319.g12797 ⟨a12796, trivial, trivial⟩

theorem a12798 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0319.g12798 ⟨trivial, trivial, trivial⟩

theorem a12799 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 1, 3, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0319.g12799 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
