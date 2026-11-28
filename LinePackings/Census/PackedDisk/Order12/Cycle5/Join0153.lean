module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0612
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0613
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0614
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0615
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0148
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0150
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0151
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0152

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a24480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0612.g24480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24481 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0612.g24481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24482 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0612.g24482 ⟨a24481, trivial, trivial, trivial, trivial, a24480, trivial⟩

theorem a24483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0612.g24483 ⟨a24482, a24479, trivial⟩

theorem a24484 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0612.g24484 ⟨trivial, a24483, trivial⟩

theorem a24485 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0612.g24485 ⟨trivial, trivial, trivial, trivial⟩

theorem a24486 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0612.g24486 ⟨trivial, a24485, trivial⟩

theorem a24487 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0612.g24487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24488 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0612.g24488 ⟨trivial, trivial, trivial, trivial⟩

theorem a24489 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0612.g24489 ⟨trivial, trivial, a24488, trivial⟩

theorem a24490 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0612.g24490 ⟨trivial, a24489, trivial⟩

theorem a24491 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0612.g24491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24492 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0612.g24492 ⟨a24491, a24490, trivial, a24487, trivial, trivial, a24486, trivial⟩

theorem a24493 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0612.g24493 ⟨a24492, a24484, trivial, trivial⟩

theorem a24494 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0612.g24494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24495 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0612.g24495 ⟨a24494, trivial, trivial⟩

theorem a24496 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0612.g24496 ⟨trivial, trivial, a24495, trivial⟩

theorem a24497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0612.g24497 ⟨trivial, trivial, trivial⟩

theorem a24498 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0612.g24498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24499 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0612.g24499 ⟨trivial, trivial, trivial⟩

theorem a24500 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0612.g24500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24501 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0612.g24501 ⟨a24500, a24499, trivial, trivial, trivial, trivial, a24498, trivial⟩

theorem a24502 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0612.g24502 ⟨a24501, a24497, trivial, trivial⟩

theorem a24503 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0612.g24503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24504 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0612.g24504 ⟨trivial, trivial, trivial, trivial, trivial, a24503, trivial⟩

theorem a24505 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0612.g24505 ⟨a24504, a24502, trivial⟩

theorem a24506 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0612.g24506 ⟨trivial, a24505, trivial⟩

theorem a24507 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0612.g24507 ⟨trivial, trivial, trivial, trivial⟩

theorem a24508 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0612.g24508 ⟨trivial, trivial, a24507, trivial⟩

theorem a24509 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0612.g24509 ⟨trivial, trivial, trivial, trivial⟩

theorem a24510 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0612.g24510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24511 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0612.g24511 ⟨trivial, a24510, trivial⟩

theorem a24512 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0612.g24512 ⟨trivial, a24511, trivial⟩

theorem a24513 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0612.g24513 ⟨trivial, a24512, trivial, trivial⟩

theorem a24514 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0612.g24514 ⟨trivial, trivial, trivial, trivial⟩

theorem a24515 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0612.g24515 ⟨trivial, trivial, a24514, trivial⟩

theorem a24516 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0612.g24516 ⟨trivial, a24515, trivial⟩

theorem a24517 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0612.g24517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24518 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0612.g24518 ⟨a24517, a24516, a24513, a24509, trivial, trivial, a24508, trivial⟩

theorem a24519 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0612.g24519 ⟨a24518, a24506, trivial, trivial⟩

theorem a24520 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24520 ⟨trivial, a24519, trivial⟩

theorem a24521 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0613.g24521 ⟨trivial, trivial, trivial, trivial⟩

theorem a24522 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24522 ⟨trivial, a24521, trivial⟩

theorem a24523 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24523 ⟨trivial, a24522, trivial⟩

theorem a24524 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0613.g24524 ⟨trivial, a24523, trivial, trivial, trivial⟩

theorem a24525 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0613.g24525 ⟨trivial, trivial, trivial, trivial⟩

theorem a24526 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0613.g24526 ⟨trivial, trivial, a24525, trivial⟩

theorem a24527 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24527 ⟨trivial, a24526, trivial⟩

theorem a24528 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0613.g24528 ⟨trivial, a24527, trivial, trivial, trivial⟩

theorem a24529 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24529 ⟨trivial, a24528, trivial⟩

theorem a24530 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0613.g24530 ⟨trivial, a24529, trivial, trivial, trivial, trivial, a24524, trivial⟩

theorem a24531 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0613.g24531 ⟨a24530, a24520, a24496, a24493, trivial⟩

theorem a24532 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0613.g24532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24533 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24533 ⟨trivial, a24532, trivial⟩

theorem a24534 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0613.g24534 ⟨a24533, a24531, trivial⟩

theorem a24535 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0613.g24535 ⟨trivial, trivial, trivial, trivial⟩

theorem a24536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24536 ⟨trivial, a24535, trivial⟩

theorem a24537 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24537 ⟨trivial, a24536, trivial⟩

theorem a24538 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0613.g24538 ⟨trivial, a24537, trivial, trivial⟩

theorem a24539 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0613.g24539 ⟨trivial, trivial, trivial, trivial⟩

theorem a24540 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24540 ⟨trivial, a24539, trivial⟩

theorem a24541 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0613.g24541 ⟨trivial, a24540, trivial, a24538, trivial⟩

theorem a24542 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0613.g24542 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24543 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24543 ⟨trivial, a24542, trivial⟩

theorem a24544 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0613.g24544 ⟨trivial, a24543, trivial, trivial⟩

theorem a24545 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0613.g24545 ⟨a24544, trivial⟩

theorem a24546 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0613.g24546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24547 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24547 ⟨trivial, a24546, trivial⟩

theorem a24548 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0613.g24548 ⟨trivial, a24547, trivial, trivial⟩

theorem a24549 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0613.g24549 ⟨a24548, trivial⟩

theorem a24550 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0613.g24550 ⟨trivial, a24549, a24545, trivial, trivial⟩

theorem a24551 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0613.g24551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24552 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0613.g24552 ⟨trivial, trivial, a24551, trivial⟩

theorem a24553 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0613.g24553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24554 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0613.g24554 ⟨a24553, trivial, trivial, trivial⟩

theorem a24555 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24555 ⟨trivial, a24554, trivial⟩

theorem a24556 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0613.g24556 ⟨trivial, a24555, trivial⟩

theorem a24557 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0613.g24557 ⟨trivial, a24556, trivial, trivial, trivial⟩

theorem a24558 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0613.g24558 ⟨trivial, trivial, trivial, trivial⟩

theorem a24559 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0613.g24559 ⟨trivial, trivial, trivial, trivial⟩

theorem a24560 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0614.g24560 ⟨trivial, a24559, trivial⟩

theorem a24561 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0614.g24561 ⟨trivial, a24560, trivial⟩

theorem a24562 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0614.g24562 ⟨trivial, a24561, a24558, trivial, trivial⟩

theorem a24563 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0614.g24563 ⟨trivial, a24562, trivial⟩

theorem a24564 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0614.g24564 ⟨trivial, a24563, trivial, trivial, a24557, trivial⟩

theorem a24565 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0614.g24565 ⟨trivial, a24564, trivial⟩

theorem a24566 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0614.g24566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24567 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0614.g24567 ⟨a24566, trivial⟩

theorem a24568 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0614.g24568 ⟨a24567, trivial, trivial, trivial, trivial, trivial⟩

theorem a24569 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0614.g24569 ⟨a24568, trivial⟩

theorem a24570 : GoodAt (mkPar 12 5) tab12 [7, 6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0614.g24570 ⟨a24569, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24571 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0614.g24571 ⟨a24570, a24565, a24552, a24550, trivial, trivial, trivial, a24541, trivial⟩

theorem a24572 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0614.g24572 ⟨a24571, a24534, a24470, a24454, trivial, trivial, a24447, trivial⟩

theorem a24573 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0614.g24573 ⟨a24572, a24428, a24257, trivial, trivial, a24236, trivial⟩

theorem a24574 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0614.g24574 ⟨a24573, a24131, a23684, trivial⟩

theorem a24575 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0614.g24575 ⟨trivial, trivial, trivial, trivial⟩

theorem a24576 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0614.g24576 ⟨trivial, trivial, trivial, trivial⟩

theorem a24577 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0614.g24577 ⟨trivial, a24576, trivial⟩

theorem a24578 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0614.g24578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24579 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0614.g24579 ⟨a24578, a24577, a24575, trivial⟩

theorem a24580 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0614.g24580 ⟨a24579, trivial⟩

theorem a24581 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0614.g24581 ⟨trivial, a24580, trivial⟩

theorem a24582 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0614.g24582 ⟨trivial, trivial, trivial⟩

theorem a24583 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0614.g24583 ⟨a24582, trivial⟩

theorem a24584 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0614.g24584 ⟨trivial, trivial, trivial, trivial⟩

theorem a24585 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0614.g24585 ⟨a24584, trivial⟩

theorem a24586 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0614.g24586 ⟨trivial, a24585, trivial, trivial, trivial, trivial⟩

theorem a24587 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0614.g24587 ⟨a24586, a24583, a24581, trivial, trivial, trivial⟩

theorem a24588 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0614.g24588 ⟨a24587, trivial, trivial⟩

theorem a24589 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0614.g24589 ⟨a24588, trivial, trivial⟩

theorem a24590 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0614.g24590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24591 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0614.g24591 ⟨a24590, trivial, trivial, trivial, trivial, trivial⟩

theorem a24592 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0614.g24592 ⟨a24591, trivial, trivial, trivial, trivial⟩

theorem a24593 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0614.g24593 ⟨a24592, a24589, trivial⟩

theorem a24594 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0614.g24594 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24595 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0614.g24595 ⟨a24594, trivial, trivial⟩

theorem a24596 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0614.g24596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24597 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0614.g24597 ⟨a24596, trivial, a24595, trivial⟩

theorem a24598 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0614.g24598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24599 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0614.g24599 ⟨a24598, trivial, trivial⟩

theorem a24600 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0615.g24600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24601 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0615.g24601 ⟨a24600, a24599, trivial⟩

theorem a24602 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0615.g24602 ⟨a24601, trivial⟩

theorem a24603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0615.g24603 ⟨trivial, trivial, trivial⟩

theorem a24604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24604 ⟨trivial, a24603, trivial⟩

theorem a24605 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0615.g24605 ⟨trivial, a24604, trivial, trivial⟩

theorem a24606 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0615.g24606 ⟨trivial, trivial, trivial, a24605, trivial⟩

theorem a24607 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0615.g24607 ⟨trivial, trivial, trivial, trivial⟩

theorem a24608 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24608 ⟨trivial, a24607, trivial⟩

theorem a24609 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24609 ⟨trivial, a24608, trivial⟩

theorem a24610 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24610 ⟨trivial, a24609, trivial⟩

theorem a24611 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0615.g24611 ⟨trivial, trivial, trivial, trivial⟩

theorem a24612 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0615.g24612 ⟨trivial, trivial, a24611, trivial⟩

theorem a24613 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0615.g24613 ⟨a24612, trivial⟩

theorem a24614 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0615.g24614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24615 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0615.g24615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a24614, trivial⟩

theorem a24616 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0615.g24616 ⟨a24615, a24613, a24610, trivial, trivial, trivial, a24606, trivial⟩

theorem a24617 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0615.g24617 ⟨a24616, a24602, trivial, trivial, a24597, trivial⟩

theorem a24618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0615.g24618 ⟨a24617, a24593, trivial⟩

theorem a24619 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0615.g24619 ⟨trivial, trivial, trivial⟩

theorem a24620 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0615.g24620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24621 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0615.g24621 ⟨a24620, a24619, trivial⟩

theorem a24622 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24622 ⟨trivial, a24621, trivial⟩

theorem a24623 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0615.g24623 ⟨a24622, trivial⟩

theorem a24624 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0615.g24624 ⟨trivial, trivial, trivial⟩

theorem a24625 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0615.g24625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24626 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0615.g24626 ⟨a24625, a24624, trivial⟩

theorem a24627 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0615.g24627 ⟨trivial, trivial, trivial⟩

theorem a24628 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0615.g24628 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24629 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0615.g24629 ⟨a24628, a24627, trivial⟩

theorem a24630 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24630 ⟨trivial, a24629, trivial⟩

theorem a24631 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0615.g24631 ⟨trivial, a24630, a24626, trivial⟩

theorem a24632 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0615.g24632 ⟨a24631, a24623, a24618, trivial⟩

theorem a24633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0615.g24633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0615.g24634 ⟨a24633, trivial, trivial⟩

theorem a24635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24635 ⟨trivial, a24634, trivial⟩

theorem a24636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0615.g24636 ⟨trivial, trivial, trivial, trivial⟩

theorem a24637 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0615.g24637 ⟨trivial, trivial, trivial, trivial⟩

theorem a24638 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24638 ⟨trivial, a24637, trivial⟩

theorem a24639 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0615.g24639 ⟨trivial, a24638, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
