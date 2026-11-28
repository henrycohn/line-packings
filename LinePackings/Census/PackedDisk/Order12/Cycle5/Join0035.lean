module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0140
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0141
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0142
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0143
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0034

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a5600 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5600 ⟨trivial, a5599, trivial⟩

theorem a5601 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5602 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0140.g5602 ⟨a5601, a5600, a5598, trivial⟩

theorem a5603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5604 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0140.g5604 ⟨trivial, trivial, trivial, trivial, a5603, trivial⟩

theorem a5605 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0140.g5605 ⟨a5604, a5602, trivial⟩

theorem a5606 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5606 ⟨trivial, a5605, trivial⟩

theorem a5607 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5608 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0140.g5608 ⟨trivial, trivial, trivial, trivial, trivial, a5607, trivial⟩

theorem a5609 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0140.g5609 ⟨trivial, trivial, a5608, trivial⟩

theorem a5610 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0140.g5610 ⟨trivial, trivial, trivial, trivial⟩

theorem a5611 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5611 ⟨trivial, a5610, trivial⟩

theorem a5612 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5613 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0140.g5613 ⟨a5612, a5611, trivial, a5609, trivial⟩

theorem a5614 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5616 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0140.g5616 ⟨trivial, trivial, trivial, a5615, trivial⟩

theorem a5617 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5617 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5618 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5618 ⟨trivial, a5617, trivial⟩

theorem a5619 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0140.g5619 ⟨trivial, a5618, a5616, trivial⟩

theorem a5620 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5620 ⟨trivial, a5619, trivial⟩

theorem a5621 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5622 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0140.g5622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5621, trivial⟩

theorem a5623 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0140.g5623 ⟨a5622, a5620, trivial, a5614, trivial, trivial, trivial, a5613, trivial⟩

theorem a5624 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0140.g5624 ⟨a5623, a5606, a5596, a5592, trivial, trivial, a5587, trivial⟩

theorem a5625 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0140.g5625 ⟨a5624, a5568, trivial, trivial⟩

theorem a5626 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0140.g5626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5627 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0140.g5627 ⟨a5626, trivial, trivial, trivial⟩

theorem a5628 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5628 ⟨trivial, a5627, trivial⟩

theorem a5629 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0140.g5629 ⟨a5628, a5625, trivial⟩

theorem a5630 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5631 ⟨trivial, a5630, trivial⟩

theorem a5632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5632 ⟨trivial, a5631, trivial⟩

theorem a5633 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5633 ⟨trivial, a5632, trivial⟩

theorem a5634 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5635 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0140.g5635 ⟨a5634, trivial, trivial, trivial, a5633, trivial⟩

theorem a5636 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5637 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5637 ⟨trivial, a5636, trivial⟩

theorem a5638 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5638 ⟨trivial, a5637, trivial⟩

theorem a5639 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5639 ⟨trivial, a5638, trivial⟩

theorem a5640 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5640 ⟨trivial, a5639, trivial⟩

theorem a5641 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0141.g5641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5642 ⟨trivial, a5641, trivial⟩

theorem a5643 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5643 ⟨trivial, a5642, trivial⟩

theorem a5644 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5644 ⟨trivial, a5643, trivial⟩

theorem a5645 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0141.g5645 ⟨trivial, trivial, trivial, trivial, trivial, a5644, trivial⟩

theorem a5646 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0141.g5646 ⟨a5645, a5640, a5635, trivial⟩

theorem a5647 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0141.g5647 ⟨trivial, trivial, trivial⟩

theorem a5648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5648 ⟨trivial, a5647, trivial⟩

theorem a5649 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0141.g5649 ⟨trivial, trivial, a5648, trivial⟩

theorem a5650 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0141.g5650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5651 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0141.g5651 ⟨a5650, trivial, trivial, trivial, trivial⟩

theorem a5652 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0141.g5652 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5653 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5653 ⟨trivial, a5652, trivial⟩

theorem a5654 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0141.g5654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5655 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0141.g5655 ⟨trivial, trivial, trivial, trivial, trivial, a5654, trivial⟩

theorem a5656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0141.g5656 ⟨a5655, a5653, trivial, a5651, trivial⟩

theorem a5657 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0141.g5657 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5658 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0141.g5658 ⟨trivial, trivial, trivial, trivial, a5657, trivial⟩

theorem a5659 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0141.g5659 ⟨a5658, a5656, trivial⟩

theorem a5660 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0141.g5660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5661 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0141.g5661 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5662 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5662 ⟨trivial, a5661, trivial⟩

theorem a5663 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0141.g5663 ⟨trivial, a5662, a5660, trivial⟩

theorem a5664 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0141.g5664 ⟨trivial, trivial, trivial, trivial⟩

theorem a5665 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5665 ⟨trivial, a5664, trivial⟩

theorem a5666 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0141.g5666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5667 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0141.g5667 ⟨a5666, a5665, trivial, trivial, trivial, a5663, trivial⟩

theorem a5668 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0141.g5668 ⟨a5667, trivial, a5659, trivial⟩

theorem a5669 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5669 ⟨trivial, a5668, trivial⟩

theorem a5670 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0141.g5670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5671 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0141.g5671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5672 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5672 ⟨trivial, a5671, trivial⟩

theorem a5673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0141.g5673 ⟨trivial, a5672, trivial, trivial, a5670, trivial⟩

theorem a5674 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5674 ⟨trivial, a5673, trivial⟩

theorem a5675 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0141.g5675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5676 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0141.g5676 ⟨a5675, trivial, trivial, a5674, trivial⟩

theorem a5677 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0141.g5677 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5678 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0141.g5678 ⟨trivial, trivial, a5677, trivial⟩

theorem a5679 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0141.g5679 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5680 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0142.g5680 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5681 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0142.g5681 ⟨trivial, trivial, trivial, trivial, a5680, trivial⟩

theorem a5682 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0142.g5682 ⟨trivial, trivial, a5681, trivial⟩

theorem a5683 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0142.g5683 ⟨trivial, trivial, trivial, trivial⟩

theorem a5684 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5684 ⟨trivial, a5683, trivial⟩

theorem a5685 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0142.g5685 ⟨trivial, a5684, trivial, a5682, trivial⟩

theorem a5686 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5686 ⟨trivial, a5685, trivial⟩

theorem a5687 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0142.g5687 ⟨trivial, trivial, trivial⟩

theorem a5688 : GoodAt (mkPar 12 5) tab12 [0, 8, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0142.g5688 ⟨trivial, trivial, trivial, a5687, trivial⟩

theorem a5689 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0142.g5689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5690 : GoodAt (mkPar 12 5) tab12 [8, 8, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0142.g5690 ⟨a5689, trivial⟩

theorem a5691 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0142.g5691 ⟨a5690, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a5688, trivial⟩

theorem a5692 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 102 Block0142.g5692 ⟨a5691, a5686, trivial, trivial, a5679, a5678, trivial, trivial, a5676, trivial⟩

theorem a5693 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0142.g5693 ⟨a5692, a5669, a5649, a5646, trivial, trivial⟩

theorem a5694 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0142.g5694 ⟨trivial, trivial, trivial, trivial⟩

theorem a5695 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0142.g5695 ⟨a5694, trivial, trivial⟩

theorem a5696 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0142.g5696 ⟨trivial, trivial, trivial, trivial⟩

theorem a5697 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0142.g5697 ⟨a5696, a5695, trivial⟩

theorem a5698 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0142.g5698 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5699 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0142.g5699 ⟨trivial, trivial, trivial⟩

theorem a5700 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0142.g5700 ⟨trivial, trivial, a5699, trivial⟩

theorem a5701 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0142.g5701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5702 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0142.g5702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5703 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0142.g5703 ⟨a5702, trivial, a5701, trivial⟩

theorem a5704 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0142.g5704 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5705 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0142.g5705 ⟨trivial, trivial, trivial, trivial, trivial, a5704, trivial⟩

theorem a5706 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0142.g5706 ⟨a5705, trivial, a5703, trivial⟩

theorem a5707 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5707 ⟨trivial, a5706, trivial⟩

theorem a5708 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0142.g5708 ⟨trivial, trivial, trivial, trivial⟩

theorem a5709 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0142.g5709 ⟨trivial, trivial, trivial, a5708, trivial⟩

theorem a5710 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0142.g5710 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5711 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5711 ⟨trivial, a5710, trivial⟩

theorem a5712 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0142.g5712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5713 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0142.g5713 ⟨a5712, a5711, trivial, trivial, trivial, trivial, trivial, a5709, trivial⟩

theorem a5714 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0142.g5714 ⟨a5713, a5707, a5700, a5698, trivial, trivial⟩

theorem a5715 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5715 ⟨trivial, a5714, trivial⟩

theorem a5716 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0142.g5716 ⟨trivial, trivial, trivial, trivial⟩

theorem a5717 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0142.g5717 ⟨a5716, a5715, trivial⟩

theorem a5718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0142.g5718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5719 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0142.g5719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5720 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0143.g5720 ⟨a5719, trivial, trivial, a5718, trivial⟩

theorem a5721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0143.g5721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5722 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0143.g5722 ⟨trivial, trivial, trivial, trivial, a5721, trivial⟩

theorem a5723 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0143.g5723 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5724 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0143.g5724 ⟨a5723, a5722, trivial⟩

theorem a5725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0143.g5725 ⟨trivial, trivial, trivial, trivial⟩

theorem a5726 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0143.g5726 ⟨trivial, trivial, trivial, trivial, a5725, trivial⟩

theorem a5727 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0143.g5727 ⟨a5726, a5724, trivial⟩

theorem a5728 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5728 ⟨trivial, a5727, trivial⟩

theorem a5729 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0143.g5729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5730 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5730 ⟨trivial, a5729, trivial⟩

theorem a5731 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0143.g5731 ⟨trivial, trivial, a5730, trivial⟩

theorem a5732 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0143.g5732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5733 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0143.g5733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5734 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0143.g5734 ⟨trivial, trivial, a5733, trivial⟩

theorem a5735 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0143.g5735 ⟨trivial, trivial, a5734, trivial⟩

theorem a5736 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5736 ⟨trivial, a5735, trivial⟩

theorem a5737 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0143.g5737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5738 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 54 Block0143.g5738 ⟨a5737, a5736, trivial, trivial, a5732, trivial, trivial, a5731, trivial⟩

theorem a5739 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0143.g5739 ⟨a5738, a5728, a5720, trivial, trivial⟩

theorem a5740 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5740 ⟨trivial, a5739, trivial⟩

theorem a5741 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0143.g5741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5742 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0143.g5742 ⟨trivial, trivial, trivial, a5741, trivial⟩

theorem a5743 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0143.g5743 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5744 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0143.g5744 ⟨trivial, trivial, trivial, trivial, a5743, trivial⟩

theorem a5745 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5745 ⟨trivial, a5744, trivial⟩

theorem a5746 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0143.g5746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5747 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0143.g5747 ⟨a5746, trivial, trivial, a5745, trivial⟩

theorem a5748 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5748 ⟨trivial, a5747, trivial⟩

theorem a5749 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0143.g5749 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5750 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0143.g5750 ⟨a5749, trivial⟩

theorem a5751 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0143.g5751 ⟨trivial, trivial, trivial, a5750, trivial⟩

theorem a5752 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0143.g5752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5753 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0143.g5753 ⟨a5752, trivial⟩

theorem a5754 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0143.g5754 ⟨a5753, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a5751, trivial⟩

theorem a5755 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 13 Block0143.g5755 ⟨a5754, a5748, trivial, trivial, a5742, trivial, trivial⟩

theorem a5756 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0143.g5756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5757 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5757 ⟨trivial, a5756, trivial⟩

theorem a5758 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0143.g5758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5759 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0143.g5759 ⟨a5758, a5757, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
