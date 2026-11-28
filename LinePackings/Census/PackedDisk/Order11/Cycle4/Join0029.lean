module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0116
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0117
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0118
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0119
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0028

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a4640 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0116.g4640 ⟨trivial, trivial, trivial⟩

theorem a4641 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0116.g4641 ⟨trivial, trivial, trivial⟩

theorem a4642 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4642 ⟨trivial, a4641, trivial⟩

theorem a4643 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0116.g4643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4644 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0116.g4644 ⟨a4643, a4642, a4640, trivial⟩

theorem a4645 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4645 ⟨trivial, a4644, trivial⟩

theorem a4646 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4646 ⟨trivial, a4645, trivial⟩

theorem a4647 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0116.g4647 ⟨trivial, trivial, trivial, trivial⟩

theorem a4648 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4648 ⟨trivial, a4647, trivial⟩

theorem a4649 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0116.g4649 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4650 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0116.g4650 ⟨a4649, a4648, trivial⟩

theorem a4651 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0116.g4651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4652 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0116.g4652 ⟨a4651, trivial, trivial⟩

theorem a4653 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4653 ⟨trivial, a4652, trivial⟩

theorem a4654 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0116.g4654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4655 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0116.g4655 ⟨a4654, a4653, a4650, trivial⟩

theorem a4656 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4656 ⟨trivial, a4655, trivial⟩

theorem a4657 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0116.g4657 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4658 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0116.g4658 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4659 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0116.g4659 ⟨a4658, trivial⟩

theorem a4660 : GoodAt (mkPar 11 4) tab11 [0, 3, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4660 ⟨trivial, a4659, trivial⟩

theorem a4661 : GoodAt (mkPar 11 4) tab11 [3, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4661 ⟨trivial, a4660, trivial⟩

theorem a4662 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0116.g4662 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4663 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4663 ⟨trivial, a4662, trivial⟩

theorem a4664 : GoodAt (mkPar 11 4) tab11 [4, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4664 ⟨trivial, a4663, trivial⟩

theorem a4665 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0116.g4665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4666 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4666 ⟨trivial, a4665, trivial⟩

theorem a4667 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 70 Block0116.g4667 ⟨trivial, a4666, a4664, a4661, trivial, trivial, a4657, trivial⟩

theorem a4668 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0116.g4668 ⟨a4667, a4656, a4646, a4639, trivial, trivial, a4632, trivial⟩

theorem a4669 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0116.g4669 ⟨a4668, a4627, a4604, a4592, trivial, a4579, trivial⟩

theorem a4670 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0116.g4670 ⟨a4669, trivial, trivial⟩

theorem a4671 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0116.g4671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4672 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0116.g4672 ⟨a4671, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4673 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0116.g4673 ⟨a4672, trivial, trivial⟩

theorem a4674 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4674 ⟨trivial, a4673, trivial⟩

theorem a4675 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0116.g4675 ⟨a4674, a4670, trivial⟩

theorem a4676 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0116.g4676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4677 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0116.g4677 ⟨a4676, trivial, trivial, trivial⟩

theorem a4678 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0116.g4678 ⟨a4677, trivial⟩

theorem a4679 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0116.g4679 ⟨trivial, a4678, trivial⟩

theorem a4680 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0117.g4680 ⟨trivial, trivial, trivial⟩

theorem a4681 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0117.g4681 ⟨trivial, trivial, trivial, trivial, trivial, a4680, trivial⟩

theorem a4682 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0117.g4682 ⟨a4681, a4679, trivial⟩

theorem a4683 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0117.g4683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4684 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0117.g4684 ⟨trivial, trivial, a4683, trivial⟩

theorem a4685 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0117.g4685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4686 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0117.g4686 ⟨trivial, trivial, trivial, a4685, trivial⟩

theorem a4687 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0117.g4687 ⟨trivial, trivial, trivial⟩

theorem a4688 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4688 ⟨trivial, a4687, trivial⟩

theorem a4689 : GoodAt (mkPar 11 4) tab11 [2, 4, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4689 ⟨trivial, a4688, trivial⟩

theorem a4690 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0117.g4690 ⟨trivial, a4689, trivial, trivial, trivial⟩

theorem a4691 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0117.g4691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4692 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0117.g4692 ⟨a4691, trivial, trivial, trivial⟩

theorem a4693 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4693 ⟨trivial, a4692, trivial⟩

theorem a4694 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4694 ⟨trivial, a4693, trivial⟩

theorem a4695 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0117.g4695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4696 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0117.g4696 ⟨a4695, trivial, trivial, trivial⟩

theorem a4697 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4697 ⟨trivial, a4696, trivial⟩

theorem a4698 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4698 ⟨trivial, a4697, trivial⟩

theorem a4699 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4699 ⟨trivial, a4698, trivial⟩

theorem a4700 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0117.g4700 ⟨trivial, trivial, trivial⟩

theorem a4701 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0117.g4701 ⟨trivial, trivial, trivial, trivial, trivial, a4700, trivial⟩

theorem a4702 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0117.g4702 ⟨a4701, a4699, a4694, trivial⟩

theorem a4703 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4703 ⟨trivial, a4702, trivial⟩

theorem a4704 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0117.g4704 ⟨trivial, trivial, trivial, trivial⟩

theorem a4705 : GoodAt (mkPar 11 4) tab11 [5, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0117.g4705 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4706 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0117.g4706 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4707 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4707 ⟨trivial, a4706, trivial⟩

theorem a4708 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4708 ⟨trivial, a4707, trivial⟩

theorem a4709 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0117.g4709 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4710 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4710 ⟨trivial, a4709, trivial⟩

theorem a4711 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4711 ⟨trivial, a4710, trivial⟩

theorem a4712 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4712 ⟨trivial, a4711, trivial⟩

theorem a4713 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0117.g4713 ⟨trivial, a4712, trivial, a4708, trivial⟩

theorem a4714 : GoodAt (mkPar 11 4) tab11 [7, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0117.g4714 ⟨trivial, a4713, trivial⟩

theorem a4715 : GoodAt (mkPar 11 4) tab11 [8, 6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0117.g4715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4716 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 94 Block0117.g4716 ⟨a4715, a4714, trivial, a4705, trivial, trivial, trivial, trivial, a4704, trivial⟩

theorem a4717 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0117.g4717 ⟨a4716, a4703, a4690, a4686, a4684, trivial, a4682, trivial⟩

theorem a4718 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0117.g4718 ⟨a4717, trivial, trivial⟩

theorem a4719 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0117.g4719 ⟨trivial, trivial, trivial⟩

theorem a4720 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0118.g4720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4721 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0118.g4721 ⟨trivial, trivial, trivial, trivial, a4720, trivial⟩

theorem a4722 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0118.g4722 ⟨a4721, trivial, trivial⟩

theorem a4723 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4723 ⟨trivial, a4722, trivial⟩

theorem a4724 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0118.g4724 ⟨trivial, trivial, trivial, trivial⟩

theorem a4725 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0118.g4725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4724, trivial⟩

theorem a4726 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0118.g4726 ⟨a4725, trivial, trivial, trivial⟩

theorem a4727 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0118.g4727 ⟨a4726, a4723, trivial⟩

theorem a4728 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0118.g4728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4729 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0118.g4729 ⟨a4728, trivial, trivial, trivial⟩

theorem a4730 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4730 ⟨trivial, a4729, trivial⟩

theorem a4731 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0118.g4731 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4732 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0118.g4732 ⟨a4731, a4730, trivial⟩

theorem a4733 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0118.g4733 ⟨trivial, trivial, trivial⟩

theorem a4734 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0118.g4734 ⟨trivial, trivial, trivial⟩

theorem a4735 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4735 ⟨trivial, a4734, trivial⟩

theorem a4736 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0118.g4736 ⟨trivial, trivial, trivial, trivial⟩

theorem a4737 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0118.g4737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a4736, trivial⟩

theorem a4738 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0118.g4738 ⟨a4737, a4735, a4733, trivial, a4732, trivial⟩

theorem a4739 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0118.g4739 ⟨a4738, a4727, trivial⟩

theorem a4740 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4740 ⟨trivial, a4739, trivial⟩

theorem a4741 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0118.g4741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4742 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0118.g4742 ⟨a4741, trivial, trivial⟩

theorem a4743 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0118.g4743 ⟨a4742, trivial⟩

theorem a4744 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4744 ⟨trivial, a4743, trivial⟩

theorem a4745 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0118.g4745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4746 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0118.g4746 ⟨a4745, a4744, trivial⟩

theorem a4747 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0118.g4747 ⟨trivial, trivial, trivial, trivial⟩

theorem a4748 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4748 ⟨trivial, a4747, trivial⟩

theorem a4749 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0118.g4749 ⟨trivial, trivial, trivial, trivial⟩

theorem a4750 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0118.g4750 ⟨trivial, trivial, trivial⟩

theorem a4751 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4751 ⟨trivial, a4750, trivial⟩

theorem a4752 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0118.g4752 ⟨trivial, trivial, trivial⟩

theorem a4753 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4753 ⟨trivial, a4752, trivial⟩

theorem a4754 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0118.g4754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4755 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0118.g4755 ⟨a4754, a4753, a4751, trivial⟩

theorem a4756 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4756 ⟨trivial, a4755, trivial⟩

theorem a4757 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0118.g4757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4758 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0118.g4758 ⟨trivial, a4757, trivial⟩

theorem a4759 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0118.g4759 ⟨trivial, a4758, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4760 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 18 Block0119.g4760 ⟨a4759, a4756, trivial, a4749, a4748, trivial, a4746, trivial⟩

theorem a4761 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0119.g4761 ⟨a4760, a4740, trivial, trivial⟩

theorem a4762 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0119.g4762 ⟨trivial, trivial, trivial, trivial⟩

theorem a4763 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4763 ⟨trivial, a4762, trivial⟩

theorem a4764 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0119.g4764 ⟨a4763, a4761, trivial⟩

theorem a4765 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0119.g4765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4766 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0119.g4766 ⟨a4765, trivial, trivial, trivial⟩

theorem a4767 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4767 ⟨trivial, a4766, trivial⟩

theorem a4768 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4768 ⟨trivial, a4767, trivial⟩

theorem a4769 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0119.g4769 ⟨trivial, trivial, trivial⟩

theorem a4770 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0119.g4770 ⟨trivial, trivial, trivial, trivial, trivial, a4769, trivial⟩

theorem a4771 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0119.g4771 ⟨a4770, a4768, trivial⟩

theorem a4772 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4772 ⟨trivial, a4771, trivial⟩

theorem a4773 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0119.g4773 ⟨trivial, trivial, trivial, trivial⟩

theorem a4774 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4774 ⟨trivial, a4773, trivial⟩

theorem a4775 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0119.g4775 ⟨trivial, a4774, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4776 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0119.g4776 ⟨a4775, a4772, trivial, trivial⟩

theorem a4777 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0119.g4777 ⟨trivial, trivial, trivial, trivial⟩

theorem a4778 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0119.g4778 ⟨trivial, trivial, a4777, trivial⟩

theorem a4779 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0119.g4779 ⟨trivial, trivial, trivial, trivial⟩

theorem a4780 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4780 ⟨trivial, a4779, trivial⟩

theorem a4781 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0119.g4781 ⟨trivial, a4780, a4778, trivial⟩

theorem a4782 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0119.g4782 ⟨trivial, trivial, trivial⟩

theorem a4783 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4783 ⟨trivial, a4782, trivial⟩

theorem a4784 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0119.g4784 ⟨trivial, a4783, trivial, trivial, trivial⟩

theorem a4785 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0119.g4785 ⟨trivial, trivial, a4784, trivial⟩

theorem a4786 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0119.g4786 ⟨trivial, trivial, trivial, trivial⟩

theorem a4787 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0119.g4787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4788 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0119.g4788 ⟨a4787, trivial, trivial, trivial, trivial⟩

theorem a4789 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4789 ⟨trivial, a4788, trivial⟩

theorem a4790 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0119.g4790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4791 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0119.g4791 ⟨a4790, a4789, trivial⟩

theorem a4792 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0119.g4792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4793 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4793 ⟨trivial, a4792, trivial⟩

theorem a4794 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4794 ⟨trivial, a4793, trivial⟩

theorem a4795 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0119.g4795 ⟨trivial, trivial, trivial, trivial⟩

theorem a4796 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4796 ⟨trivial, a4795, trivial⟩

theorem a4797 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0119.g4797 ⟨trivial, a4796, trivial, trivial, trivial, a4794, trivial⟩

theorem a4798 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0119.g4798 ⟨a4797, a4791, trivial⟩

theorem a4799 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0119.g4799 ⟨trivial, a4798, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
