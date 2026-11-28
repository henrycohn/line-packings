module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0140
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0141
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0142
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0143
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0034

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a5600 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0140.g5600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5599, trivial⟩

theorem a5601 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0140.g5601 ⟨a5600, a5598, trivial, trivial, trivial, trivial⟩

theorem a5602 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5602 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5603 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5603 ⟨trivial, a5602, trivial⟩

theorem a5604 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0140.g5604 ⟨trivial, a5603, trivial, trivial, trivial, trivial⟩

theorem a5605 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0140.g5605 ⟨a5604, a5601, trivial⟩

theorem a5606 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5607 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0140.g5607 ⟨a5606, trivial, trivial, trivial, trivial⟩

theorem a5608 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5609 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0140.g5609 ⟨a5608, a5607, trivial⟩

theorem a5610 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5610 ⟨trivial, a5609, trivial⟩

theorem a5611 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0140.g5611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5612 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5612 ⟨trivial, a5611, trivial⟩

theorem a5613 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0140.g5613 ⟨trivial, trivial, trivial, trivial⟩

theorem a5614 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5614 ⟨trivial, a5613, trivial⟩

theorem a5615 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0140.g5615 ⟨trivial, a5614, trivial, trivial, trivial, a5612, trivial⟩

theorem a5616 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0140.g5616 ⟨a5615, a5610, a5605, trivial⟩

theorem a5617 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0140.g5617 ⟨trivial, trivial, trivial, trivial⟩

theorem a5618 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5618 ⟨trivial, a5617, trivial⟩

theorem a5619 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0140.g5619 ⟨trivial, a5618, trivial, trivial⟩

theorem a5620 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5621 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0140.g5621 ⟨a5620, trivial, trivial, trivial, trivial, trivial⟩

theorem a5622 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0140.g5622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5623 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0140.g5623 ⟨a5622, trivial, a5621, trivial⟩

theorem a5624 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5625 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5626 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0140.g5626 ⟨a5625, trivial, a5624, trivial⟩

theorem a5627 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5627 ⟨trivial, a5626, trivial⟩

theorem a5628 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0140.g5628 ⟨trivial, trivial, trivial, trivial⟩

theorem a5629 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5630 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5630 ⟨trivial, a5629, trivial⟩

theorem a5631 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0140.g5631 ⟨trivial, a5630, trivial, trivial, trivial, a5628, trivial⟩

theorem a5632 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0140.g5632 ⟨a5631, a5627, trivial, a5623, trivial⟩

theorem a5633 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5633 ⟨trivial, a5632, trivial⟩

theorem a5634 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0140.g5634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5635 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0140.g5635 ⟨trivial, trivial, a5634, trivial⟩

theorem a5636 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0140.g5636 ⟨trivial, trivial, trivial, trivial⟩

theorem a5637 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0140.g5637 ⟨trivial, a5636, trivial⟩

theorem a5638 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0140.g5638 ⟨trivial, a5637, trivial, a5635, trivial⟩

theorem a5639 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0140.g5639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5640 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0141.g5640 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5641 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5641 ⟨trivial, a5640, trivial⟩

theorem a5642 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0141.g5642 ⟨trivial, a5641, trivial, trivial, a5639, trivial⟩

theorem a5643 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5643 ⟨trivial, a5642, trivial⟩

theorem a5644 : GoodAt (mkPar 11 4) tab11 [6, 6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0141.g5644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5645 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0141.g5645 ⟨a5644, a5643, trivial, trivial, trivial, trivial, a5638, trivial⟩

theorem a5646 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0141.g5646 ⟨a5645, a5633, trivial, a5619, trivial, trivial, a5616, trivial⟩

theorem a5647 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0141.g5647 ⟨a5646, a5596, a5550, a5549, trivial, a5545, trivial⟩

theorem a5648 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0141.g5648 ⟨a5647, a5486, trivial, trivial⟩

theorem a5649 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0141.g5649 ⟨trivial, trivial, trivial, trivial⟩

theorem a5650 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0141.g5650 ⟨trivial, trivial, trivial, trivial⟩

theorem a5651 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0141.g5651 ⟨a5650, a5649, trivial⟩

theorem a5652 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0141.g5652 ⟨trivial, trivial, trivial, trivial⟩

theorem a5653 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0141.g5653 ⟨a5652, a5651, trivial⟩

theorem a5654 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5654 ⟨trivial, a5653, trivial⟩

theorem a5655 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0141.g5655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5656 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5656 ⟨trivial, a5655, trivial⟩

theorem a5657 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5657 ⟨trivial, a5656, trivial⟩

theorem a5658 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0141.g5658 ⟨trivial, trivial, trivial⟩

theorem a5659 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0141.g5659 ⟨trivial, trivial, a5658, trivial⟩

theorem a5660 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5660 ⟨trivial, a5659, trivial⟩

theorem a5661 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0141.g5661 ⟨trivial, trivial, trivial, trivial⟩

theorem a5662 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0141.g5662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5661, trivial⟩

theorem a5663 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0141.g5663 ⟨a5662, a5660, trivial, trivial, trivial, a5657, trivial⟩

theorem a5664 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0141.g5664 ⟨a5663, a5654, trivial, trivial⟩

theorem a5665 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0141.g5665 ⟨trivial, trivial, trivial, trivial⟩

theorem a5666 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5666 ⟨trivial, a5665, trivial⟩

theorem a5667 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0141.g5667 ⟨a5666, a5664, trivial⟩

theorem a5668 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0141.g5668 ⟨a5667, a5648, trivial⟩

theorem a5669 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0141.g5669 ⟨trivial, trivial, trivial⟩

theorem a5670 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0141.g5670 ⟨trivial, trivial, trivial, trivial, a5669, trivial⟩

theorem a5671 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0141.g5671 ⟨a5670, trivial, trivial, trivial⟩

theorem a5672 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5672 ⟨trivial, a5671, trivial⟩

theorem a5673 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0141.g5673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5674 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0141.g5674 ⟨a5673, trivial, trivial, trivial, trivial⟩

theorem a5675 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0141.g5675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5676 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0141.g5676 ⟨trivial, a5675, trivial⟩

theorem a5677 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0141.g5677 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5678 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0141.g5678 ⟨a5677, a5676, trivial, trivial, a5674, trivial⟩

theorem a5679 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0141.g5679 ⟨a5678, a5672, trivial, trivial⟩

theorem a5680 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0142.g5680 ⟨trivial, trivial, trivial, trivial⟩

theorem a5681 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5681 ⟨trivial, a5680, trivial⟩

theorem a5682 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0142.g5682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5683 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0142.g5683 ⟨a5682, a5681, trivial, trivial⟩

theorem a5684 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5684 ⟨trivial, a5683, trivial⟩

theorem a5685 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0142.g5685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5686 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0142.g5686 ⟨trivial, trivial, trivial, trivial, trivial, a5685, trivial⟩

theorem a5687 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0142.g5687 ⟨a5686, a5684, trivial, trivial, trivial⟩

theorem a5688 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0142.g5688 ⟨a5687, a5679, trivial⟩

theorem a5689 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0142.g5689 ⟨trivial, trivial, trivial⟩

theorem a5690 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0142.g5690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5691 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0142.g5691 ⟨a5690, trivial, a5689, trivial⟩

theorem a5692 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0142.g5692 ⟨a5691, a5688, trivial⟩

theorem a5693 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0142.g5693 ⟨trivial, trivial, trivial⟩

theorem a5694 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0142.g5694 ⟨a5693, a5692, trivial⟩

theorem a5695 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0142.g5695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5696 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0142.g5696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5697 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0142.g5697 ⟨a5696, trivial, trivial, trivial, trivial, trivial⟩

theorem a5698 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5698 ⟨trivial, a5697, trivial⟩

theorem a5699 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0142.g5699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5700 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0142.g5700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5701 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5701 ⟨trivial, a5700, trivial⟩

theorem a5702 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0142.g5702 ⟨trivial, a5701, trivial, trivial, trivial, trivial, a5699, trivial⟩

theorem a5703 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0142.g5703 ⟨a5702, a5698, a5695, trivial, trivial⟩

theorem a5704 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0142.g5704 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5705 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0142.g5705 ⟨a5704, a5703, trivial⟩

theorem a5706 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0142.g5706 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5707 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0142.g5707 ⟨a5706, a5705, trivial⟩

theorem a5708 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0142.g5708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5709 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0142.g5709 ⟨a5708, trivial, trivial, trivial, trivial, trivial⟩

theorem a5710 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5710 ⟨trivial, a5709, trivial⟩

theorem a5711 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0142.g5711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5712 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0142.g5712 ⟨trivial, trivial, trivial, trivial, trivial, a5711, trivial⟩

theorem a5713 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0142.g5713 ⟨a5712, a5710, trivial, trivial, trivial⟩

theorem a5714 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0142.g5714 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5715 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0142.g5715 ⟨a5714, a5713, trivial⟩

theorem a5716 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0142.g5716 ⟨trivial, trivial, trivial⟩

theorem a5717 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0142.g5717 ⟨trivial, a5716, trivial⟩

theorem a5718 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0142.g5718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5719 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0142.g5719 ⟨a5718, a5717, a5715, trivial⟩

theorem a5720 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5720 ⟨trivial, a5719, trivial⟩

theorem a5721 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0143.g5721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5722 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5722 ⟨trivial, a5721, trivial⟩

theorem a5723 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0143.g5723 ⟨trivial, a5722, trivial, trivial, trivial, trivial⟩

theorem a5724 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5724 ⟨trivial, a5723, trivial⟩

theorem a5725 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0143.g5725 ⟨trivial, trivial, a5724, trivial⟩

theorem a5726 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0143.g5726 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5727 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0143.g5727 ⟨trivial, trivial, a5726, trivial⟩

theorem a5728 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0143.g5728 ⟨trivial, trivial, trivial, a5727, trivial⟩

theorem a5729 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5729 ⟨trivial, a5728, trivial⟩

theorem a5730 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0143.g5730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5731 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0143.g5731 ⟨a5730, a5729, trivial, trivial, trivial, trivial, trivial, trivial, a5725, trivial⟩

theorem a5732 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0143.g5732 ⟨a5731, a5720, trivial, trivial, trivial, trivial, a5707, trivial⟩

theorem a5733 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0143.g5733 ⟨a5732, a5694, trivial, trivial⟩

theorem a5734 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0143.g5734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5735 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0143.g5735 ⟨a5734, trivial⟩

theorem a5736 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0143.g5736 ⟨a5735, trivial⟩

theorem a5737 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0143.g5737 ⟨trivial, trivial, trivial⟩

theorem a5738 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0143.g5738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5739 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0143.g5739 ⟨a5738, a5737, trivial, trivial, trivial⟩

theorem a5740 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0143.g5740 ⟨a5739, trivial⟩

theorem a5741 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5741 ⟨trivial, a5740, trivial⟩

theorem a5742 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0143.g5742 ⟨a5741, a5736, trivial⟩

theorem a5743 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0143.g5743 ⟨trivial, trivial, trivial⟩

theorem a5744 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0143.g5744 ⟨trivial, trivial, trivial, trivial⟩

theorem a5745 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0143.g5745 ⟨a5744, a5743, trivial⟩

theorem a5746 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0143.g5746 ⟨trivial, trivial, a5745, trivial⟩

theorem a5747 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0143.g5747 ⟨trivial, trivial, trivial, trivial⟩

theorem a5748 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5748 ⟨trivial, a5747, trivial⟩

theorem a5749 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0143.g5749 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5750 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0143.g5750 ⟨trivial, trivial, trivial, a5749, trivial⟩

theorem a5751 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0143.g5751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5752 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0143.g5752 ⟨a5751, trivial, trivial, trivial, a5750, trivial⟩

theorem a5753 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0143.g5753 ⟨a5752, a5748, trivial, trivial, trivial⟩

theorem a5754 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0143.g5754 ⟨trivial, trivial, trivial, trivial⟩

theorem a5755 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0143.g5755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5756 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0143.g5756 ⟨trivial, a5755, trivial⟩

theorem a5757 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0143.g5757 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5758 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0143.g5758 ⟨trivial, trivial, trivial, trivial, trivial, a5757, trivial⟩

theorem a5759 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0143.g5759 ⟨a5758, a5756, a5754, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
