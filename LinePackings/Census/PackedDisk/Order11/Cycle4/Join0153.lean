module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0612
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0613
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0614
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0615
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0152

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a24480 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0612.g24480 ⟨a24479, a24478, trivial, trivial, trivial⟩

theorem a24481 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24481 ⟨trivial, a24480, trivial⟩

theorem a24482 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24482 ⟨trivial, a24481, trivial⟩

theorem a24483 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24483 ⟨trivial, a24482, trivial⟩

theorem a24484 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0612.g24484 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24485 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24485 ⟨trivial, a24484, trivial⟩

theorem a24486 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24486 ⟨trivial, a24485, trivial⟩

theorem a24487 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0612.g24487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24488 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24488 ⟨trivial, a24487, trivial⟩

theorem a24489 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0612.g24489 ⟨trivial, trivial, a24488, trivial⟩

theorem a24490 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24490 ⟨trivial, a24489, trivial⟩

theorem a24491 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0612.g24491 ⟨trivial, a24490, trivial, trivial, trivial, trivial, trivial, a24486, trivial⟩

theorem a24492 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0612.g24492 ⟨a24491, a24483, trivial, trivial, trivial⟩

theorem a24493 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24493 ⟨trivial, a24492, trivial⟩

theorem a24494 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0612.g24494 ⟨trivial, trivial, trivial⟩

theorem a24495 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0612.g24495 ⟨trivial, a24494, trivial, trivial, trivial⟩

theorem a24496 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0612.g24496 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24497 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0612.g24497 ⟨trivial, trivial, a24496, trivial⟩

theorem a24498 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0612.g24498 ⟨trivial, trivial, a24497, trivial⟩

theorem a24499 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24499 ⟨trivial, a24498, trivial⟩

theorem a24500 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0612.g24500 ⟨trivial, a24499, trivial, trivial, trivial, trivial⟩

theorem a24501 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24501 ⟨trivial, a24500, trivial⟩

theorem a24502 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0612.g24502 ⟨trivial, a24501, trivial, trivial, trivial, trivial, trivial, a24495, trivial⟩

theorem a24503 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0612.g24503 ⟨a24502, a24493, trivial, trivial, trivial, trivial, trivial, a24476, trivial⟩

theorem a24504 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0612.g24504 ⟨a24503, a24469, a24435, a24430, trivial, a24428, trivial⟩

theorem a24505 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0612.g24505 ⟨a24504, trivial, trivial⟩

theorem a24506 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0612.g24506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24507 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0612.g24507 ⟨a24506, trivial, trivial, trivial, trivial⟩

theorem a24508 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24508 ⟨trivial, a24507, trivial⟩

theorem a24509 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0612.g24509 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24510 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0612.g24510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24509, trivial⟩

theorem a24511 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0612.g24511 ⟨a24510, a24508, trivial, trivial⟩

theorem a24512 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24512 ⟨trivial, a24511, trivial⟩

theorem a24513 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24513 ⟨trivial, a24512, trivial⟩

theorem a24514 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0612.g24514 ⟨trivial, trivial, trivial⟩

theorem a24515 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24515 ⟨trivial, a24514, trivial⟩

theorem a24516 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24516 ⟨trivial, a24515, trivial⟩

theorem a24517 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24517 ⟨trivial, a24516, trivial⟩

theorem a24518 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0612.g24518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24519 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0612.g24519 ⟨trivial, a24518, trivial⟩

theorem a24520 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0613.g24520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24521 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0613.g24521 ⟨a24520, a24519, trivial, trivial⟩

theorem a24522 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24522 ⟨trivial, a24521, trivial⟩

theorem a24523 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24523 ⟨trivial, a24522, trivial⟩

theorem a24524 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24524 ⟨trivial, a24523, trivial⟩

theorem a24525 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0613.g24525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24526 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24526 ⟨trivial, a24525, trivial⟩

theorem a24527 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0613.g24527 ⟨trivial, trivial, a24526, trivial⟩

theorem a24528 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0613.g24528 ⟨trivial, trivial, trivial⟩

theorem a24529 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0613.g24529 ⟨trivial, trivial, a24528, trivial⟩

theorem a24530 : GoodAt (mkPar 11 4) tab11 [7, 6, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24530 ⟨trivial, a24529, trivial⟩

theorem a24531 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 9 382 Block0613.g24531 ⟨trivial, a24530, trivial, trivial, trivial, trivial, trivial, trivial, a24527, trivial⟩

theorem a24532 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0613.g24532 ⟨a24531, a24524, a24517, trivial, trivial, trivial, a24513, trivial⟩

theorem a24533 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0613.g24533 ⟨a24532, trivial, trivial⟩

theorem a24534 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24534 ⟨trivial, a24533, trivial⟩

theorem a24535 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0613.g24535 ⟨trivial, trivial, trivial, trivial⟩

theorem a24536 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0613.g24536 ⟨a24535, trivial⟩

theorem a24537 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24537 ⟨trivial, a24536, trivial⟩

theorem a24538 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 254 Block0613.g24538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a24537, trivial⟩

theorem a24539 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0613.g24539 ⟨a24538, trivial, trivial⟩

theorem a24540 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0613.g24540 ⟨trivial, trivial, trivial, trivial⟩

theorem a24541 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0613.g24541 ⟨trivial, trivial, a24540, trivial⟩

theorem a24542 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0613.g24542 ⟨trivial, trivial, trivial, trivial⟩

theorem a24543 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0613.g24543 ⟨trivial, trivial, a24542, trivial⟩

theorem a24544 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0613.g24544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24545 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0613.g24545 ⟨a24544, trivial, trivial⟩

theorem a24546 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24546 ⟨trivial, a24545, trivial⟩

theorem a24547 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24547 ⟨trivial, a24546, trivial⟩

theorem a24548 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24548 ⟨trivial, a24547, trivial⟩

theorem a24549 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0613.g24549 ⟨trivial, trivial, trivial, trivial⟩

theorem a24550 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24550 ⟨trivial, a24549, trivial⟩

theorem a24551 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24551 ⟨trivial, a24550, trivial⟩

theorem a24552 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 254 Block0613.g24552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a24551, trivial⟩

theorem a24553 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0613.g24553 ⟨a24552, a24548, trivial, trivial⟩

theorem a24554 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24554 ⟨trivial, a24553, trivial⟩

theorem a24555 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0613.g24555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24556 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24556 ⟨trivial, a24555, trivial⟩

theorem a24557 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24557 ⟨trivial, a24556, trivial⟩

theorem a24558 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0613.g24558 ⟨trivial, a24557, trivial⟩

theorem a24559 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0613.g24559 ⟨trivial, a24558, trivial, trivial, trivial⟩

theorem a24560 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24560 ⟨trivial, a24559, trivial⟩

theorem a24561 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 9 383 Block0614.g24561 ⟨trivial, a24560, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24562 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0614.g24562 ⟨a24561, a24554, a24543, a24541, trivial, trivial, a24539, trivial⟩

theorem a24563 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0614.g24563 ⟨a24562, a24534, trivial, trivial⟩

theorem a24564 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0614.g24564 ⟨trivial, trivial, trivial, trivial⟩

theorem a24565 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24565 ⟨trivial, a24564, trivial⟩

theorem a24566 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0614.g24566 ⟨a24565, trivial⟩

theorem a24567 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0614.g24567 ⟨trivial, trivial, trivial, trivial⟩

theorem a24568 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24568 ⟨trivial, a24567, trivial⟩

theorem a24569 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24569 ⟨trivial, a24568, trivial⟩

theorem a24570 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0614.g24570 ⟨a24569, a24566, trivial⟩

theorem a24571 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0614.g24571 ⟨trivial, trivial, trivial⟩

theorem a24572 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0614.g24572 ⟨trivial, trivial, trivial⟩

theorem a24573 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0614.g24573 ⟨trivial, trivial, trivial, trivial⟩

theorem a24574 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24574 ⟨trivial, a24573, trivial⟩

theorem a24575 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0614.g24575 ⟨trivial, trivial, trivial, trivial⟩

theorem a24576 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0614.g24576 ⟨a24575, a24574, trivial⟩

theorem a24577 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24577 ⟨trivial, a24576, trivial⟩

theorem a24578 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0614.g24578 ⟨trivial, a24577, a24572, trivial⟩

theorem a24579 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0614.g24579 ⟨trivial, trivial, trivial, trivial⟩

theorem a24580 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24580 ⟨trivial, a24579, trivial⟩

theorem a24581 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0614.g24581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24582 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0614.g24582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24581, trivial⟩

theorem a24583 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0614.g24583 ⟨a24582, a24580, trivial, trivial, trivial⟩

theorem a24584 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0614.g24584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24585 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0614.g24585 ⟨a24584, a24583, trivial⟩

theorem a24586 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0614.g24586 ⟨trivial, trivial, trivial⟩

theorem a24587 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0614.g24587 ⟨trivial, trivial, trivial, trivial, trivial, a24586, trivial⟩

theorem a24588 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0614.g24588 ⟨a24587, a24585, trivial⟩

theorem a24589 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0614.g24589 ⟨trivial, trivial, trivial, trivial⟩

theorem a24590 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0614.g24590 ⟨trivial, trivial, trivial⟩

theorem a24591 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0614.g24591 ⟨trivial, trivial, a24590, trivial⟩

theorem a24592 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24592 ⟨trivial, a24591, trivial⟩

theorem a24593 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0614.g24593 ⟨trivial, a24592, a24589, trivial⟩

theorem a24594 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0614.g24594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24595 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0614.g24595 ⟨a24594, trivial, trivial, trivial, trivial⟩

theorem a24596 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24596 ⟨trivial, a24595, trivial⟩

theorem a24597 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0614.g24597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24598 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0614.g24598 ⟨a24597, trivial, a24596, trivial⟩

theorem a24599 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0614.g24599 ⟨trivial, a24598, trivial⟩

theorem a24600 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0615.g24600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24601 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24601 ⟨trivial, a24600, trivial⟩

theorem a24602 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0615.g24602 ⟨trivial, trivial, a24601, trivial⟩

theorem a24603 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0615.g24603 ⟨trivial, trivial, trivial, trivial⟩

theorem a24604 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0615.g24604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24605 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24605 ⟨trivial, a24604, trivial⟩

theorem a24606 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0615.g24606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24607 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 30 Block0615.g24607 ⟨a24606, a24605, a24603, trivial, trivial, trivial, trivial, a24602, trivial⟩

theorem a24608 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0615.g24608 ⟨a24607, a24599, a24593, trivial, trivial, trivial, a24588, trivial⟩

theorem a24609 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0615.g24609 ⟨a24608, a24578, trivial, trivial⟩

theorem a24610 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0615.g24610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24611 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0615.g24611 ⟨a24610, trivial, trivial, trivial⟩

theorem a24612 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24612 ⟨trivial, a24611, trivial⟩

theorem a24613 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0615.g24613 ⟨a24612, a24609, trivial⟩

theorem a24614 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0615.g24614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24615 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0615.g24615 ⟨a24614, trivial⟩

theorem a24616 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24616 ⟨trivial, a24615, trivial⟩

theorem a24617 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0615.g24617 ⟨trivial, trivial, trivial⟩

theorem a24618 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0615.g24618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24619 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0615.g24619 ⟨a24618, a24617, trivial, trivial, trivial, trivial, trivial, a24616, trivial⟩

theorem a24620 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0615.g24620 ⟨a24619, trivial, trivial, trivial⟩

theorem a24621 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0615.g24621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24622 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0615.g24622 ⟨a24621, trivial, trivial, trivial⟩

theorem a24623 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24623 ⟨trivial, a24622, trivial⟩

theorem a24624 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0615.g24624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24625 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0615.g24625 ⟨a24624, a24623, trivial⟩

theorem a24626 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24626 ⟨trivial, a24625, trivial⟩

theorem a24627 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0615.g24627 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24628 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24628 ⟨trivial, a24627, trivial⟩

theorem a24629 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24629 ⟨trivial, a24628, trivial⟩

theorem a24630 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0615.g24630 ⟨trivial, trivial, trivial, trivial⟩

theorem a24631 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24631 ⟨trivial, a24630, trivial⟩

theorem a24632 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0615.g24632 ⟨trivial, a24631, trivial, trivial, trivial, trivial, trivial, a24629, trivial⟩

theorem a24633 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0615.g24633 ⟨a24632, a24626, trivial, trivial, trivial⟩

theorem a24634 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24634 ⟨trivial, a24633, trivial⟩

theorem a24635 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0615.g24635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24636 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0615.g24636 ⟨trivial, trivial, trivial, trivial⟩

theorem a24637 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24637 ⟨trivial, a24636, trivial⟩

theorem a24638 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0615.g24638 ⟨trivial, a24637, trivial, trivial, trivial, trivial⟩

theorem a24639 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 4, 2, 1, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0615.g24639 ⟨trivial, a24638, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
