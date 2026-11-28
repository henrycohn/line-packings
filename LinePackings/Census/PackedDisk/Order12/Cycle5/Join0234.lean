module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0936
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0937
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0938
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0939
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0233

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a37440 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37440 ⟨trivial, a37439, trivial⟩

theorem a37441 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37441 ⟨trivial, a37440, trivial⟩

theorem a37442 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37442 ⟨trivial, a37441, trivial⟩

theorem a37443 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0936.g37443 ⟨trivial, trivial, trivial, trivial⟩

theorem a37444 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37444 ⟨trivial, a37443, trivial⟩

theorem a37445 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37445 ⟨trivial, a37444, trivial⟩

theorem a37446 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 447 Block0936.g37446 ⟨trivial, trivial, a37445, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37447 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0936.g37447 ⟨a37446, a37442, a37438, trivial, trivial, a37435, trivial⟩

theorem a37448 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0936.g37448 ⟨a37447, trivial, trivial⟩

theorem a37449 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37449 ⟨trivial, a37448, trivial⟩

theorem a37450 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0936.g37450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37451 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0936.g37451 ⟨a37450, trivial, trivial⟩

theorem a37452 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0936.g37452 ⟨trivial, trivial, trivial, trivial⟩

theorem a37453 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0936.g37453 ⟨trivial, trivial, trivial⟩

theorem a37454 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37454 ⟨trivial, a37453, trivial⟩

theorem a37455 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0936.g37455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37456 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0936.g37456 ⟨a37455, a37454, trivial⟩

theorem a37457 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37457 ⟨trivial, a37456, trivial⟩

theorem a37458 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0936.g37458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37459 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0936.g37459 ⟨a37458, a37457, trivial, trivial⟩

theorem a37460 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37460 ⟨trivial, a37459, trivial⟩

theorem a37461 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0936.g37461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37462 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0936.g37462 ⟨a37461, a37460, a37452, trivial, trivial, a37451, trivial⟩

theorem a37463 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0936.g37463 ⟨a37462, a37449, a37432, trivial⟩

theorem a37464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0936.g37464 ⟨trivial, trivial, trivial⟩

theorem a37465 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0936.g37465 ⟨trivial, trivial, trivial⟩

theorem a37466 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37466 ⟨trivial, a37465, trivial⟩

theorem a37467 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37467 ⟨trivial, a37466, trivial⟩

theorem a37468 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0936.g37468 ⟨trivial, trivial, trivial⟩

theorem a37469 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37469 ⟨trivial, a37468, trivial⟩

theorem a37470 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0936.g37470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37471 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0936.g37471 ⟨a37470, a37469, a37467, trivial, trivial, a37464, trivial⟩

theorem a37472 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0936.g37472 ⟨a37471, trivial, trivial⟩

theorem a37473 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0936.g37473 ⟨trivial, trivial, trivial, trivial⟩

theorem a37474 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0936.g37474 ⟨trivial, trivial, trivial⟩

theorem a37475 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37475 ⟨trivial, a37474, trivial⟩

theorem a37476 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0936.g37476 ⟨trivial, a37475, trivial⟩

theorem a37477 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0936.g37477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37478 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block0936.g37478 ⟨a37477, trivial, a37476, trivial, trivial, a37473, trivial⟩

theorem a37479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0936.g37479 ⟨a37478, trivial, trivial⟩

theorem a37480 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37480 ⟨trivial, a37479, trivial⟩

theorem a37481 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0937.g37481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37482 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0937.g37482 ⟨a37481, trivial, trivial, trivial⟩

theorem a37483 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0937.g37483 ⟨trivial, trivial, trivial, trivial⟩

theorem a37484 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37484 ⟨trivial, a37483, trivial⟩

theorem a37485 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37485 ⟨trivial, a37484, trivial⟩

theorem a37486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0937.g37486 ⟨trivial, trivial, trivial⟩

theorem a37487 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37487 ⟨trivial, a37486, trivial⟩

theorem a37488 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0937.g37488 ⟨trivial, a37487, trivial, trivial⟩

theorem a37489 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37489 ⟨trivial, a37488, trivial⟩

theorem a37490 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0937.g37490 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37491 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0937.g37491 ⟨a37490, a37489, a37485, trivial, trivial, a37482, trivial⟩

theorem a37492 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0937.g37492 ⟨a37491, a37480, a37472, trivial⟩

theorem a37493 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37493 ⟨trivial, a37492, trivial⟩

theorem a37494 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0937.g37494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37495 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0937.g37495 ⟨a37494, trivial, trivial⟩

theorem a37496 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0937.g37496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37497 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0937.g37497 ⟨a37496, trivial, trivial⟩

theorem a37498 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37498 ⟨trivial, a37497, trivial⟩

theorem a37499 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0937.g37499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37500 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0937.g37500 ⟨a37499, a37498, trivial, a37495, trivial⟩

theorem a37501 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0937.g37501 ⟨trivial, trivial, trivial, trivial⟩

theorem a37502 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0937.g37502 ⟨trivial, trivial, a37501, trivial⟩

theorem a37503 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0937.g37503 ⟨trivial, trivial, trivial⟩

theorem a37504 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37504 ⟨trivial, a37503, trivial⟩

theorem a37505 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37505 ⟨trivial, a37504, trivial⟩

theorem a37506 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0937.g37506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37507 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0937.g37507 ⟨a37506, a37505, trivial, trivial⟩

theorem a37508 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0937.g37508 ⟨trivial, trivial, trivial⟩

theorem a37509 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37509 ⟨trivial, a37508, trivial⟩

theorem a37510 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37510 ⟨trivial, a37509, trivial⟩

theorem a37511 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0937.g37511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37512 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0937.g37512 ⟨a37511, a37510, trivial, trivial⟩

theorem a37513 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37513 ⟨trivial, a37512, trivial⟩

theorem a37514 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0937.g37514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37515 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0937.g37515 ⟨a37514, a37513, trivial, a37507, trivial⟩

theorem a37516 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37516 ⟨trivial, a37515, trivial⟩

theorem a37517 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0937.g37517 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37518 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0937.g37518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37519 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0937.g37519 ⟨trivial, a37518, trivial⟩

theorem a37520 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0938.g37520 ⟨trivial, a37519, trivial, trivial, trivial, trivial, trivial, a37517, trivial⟩

theorem a37521 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0938.g37521 ⟨a37520, a37516, a37502, trivial, trivial, a37500, trivial⟩

theorem a37522 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0938.g37522 ⟨a37521, a37493, a37463, trivial⟩

theorem a37523 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0938.g37523 ⟨trivial, trivial, trivial, trivial⟩

theorem a37524 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0938.g37524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37525 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0938.g37525 ⟨a37524, trivial, a37523, trivial⟩

theorem a37526 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37526 ⟨trivial, a37525, trivial⟩

theorem a37527 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0938.g37527 ⟨a37526, a37522, trivial⟩

theorem a37528 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0938.g37528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37529 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0938.g37529 ⟨a37528, trivial, trivial⟩

theorem a37530 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37530 ⟨trivial, a37529, trivial⟩

theorem a37531 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0938.g37531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37532 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0938.g37532 ⟨a37531, a37530, trivial, trivial, trivial⟩

theorem a37533 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0938.g37533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37534 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0938.g37534 ⟨a37533, trivial, trivial⟩

theorem a37535 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37535 ⟨trivial, a37534, trivial⟩

theorem a37536 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0938.g37536 ⟨trivial, a37535, trivial, trivial, trivial⟩

theorem a37537 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37537 ⟨trivial, a37536, trivial⟩

theorem a37538 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0938.g37538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37539 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37539 ⟨trivial, a37538, trivial⟩

theorem a37540 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0938.g37540 ⟨trivial, a37539, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37541 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0938.g37541 ⟨a37540, a37537, trivial, trivial, a37532, trivial⟩

theorem a37542 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0938.g37542 ⟨trivial, trivial, trivial⟩

theorem a37543 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0938.g37543 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37544 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0938.g37544 ⟨a37543, trivial, trivial, trivial⟩

theorem a37545 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0938.g37545 ⟨trivial, trivial, trivial, trivial⟩

theorem a37546 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37546 ⟨trivial, a37545, trivial⟩

theorem a37547 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0938.g37547 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37548 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0938.g37548 ⟨a37547, a37546, trivial⟩

theorem a37549 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37549 ⟨trivial, a37548, trivial⟩

theorem a37550 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0938.g37550 ⟨trivial, a37549, trivial, trivial⟩

theorem a37551 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0938.g37551 ⟨trivial, trivial, trivial, trivial⟩

theorem a37552 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0938.g37552 ⟨trivial, trivial, a37551, trivial, trivial, trivial, trivial, trivial⟩

theorem a37553 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0938.g37553 ⟨a37552, a37550, trivial, trivial⟩

theorem a37554 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37554 ⟨trivial, a37553, trivial⟩

theorem a37555 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0938.g37555 ⟨trivial, trivial, trivial, trivial⟩

theorem a37556 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0938.g37556 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37557 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0938.g37557 ⟨trivial, a37556, trivial⟩

theorem a37558 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0938.g37558 ⟨trivial, a37557, trivial, trivial, trivial, trivial, a37555, trivial⟩

theorem a37559 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0938.g37559 ⟨a37558, a37554, trivial, a37544, trivial⟩

theorem a37560 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0939.g37560 ⟨trivial, trivial, trivial, trivial⟩

theorem a37561 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0939.g37561 ⟨trivial, trivial, trivial⟩

theorem a37562 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37562 ⟨trivial, a37561, trivial⟩

theorem a37563 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37563 ⟨trivial, a37562, trivial⟩

theorem a37564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0939.g37564 ⟨trivial, a37563, trivial, trivial⟩

theorem a37565 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0939.g37565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37566 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0939.g37566 ⟨a37565, a37564, trivial, trivial⟩

theorem a37567 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0939.g37567 ⟨trivial, trivial, trivial, trivial⟩

theorem a37568 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37568 ⟨trivial, a37567, trivial⟩

theorem a37569 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0939.g37569 ⟨trivial, a37568, trivial, trivial⟩

theorem a37570 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0939.g37570 ⟨trivial, trivial, trivial⟩

theorem a37571 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37571 ⟨trivial, a37570, trivial⟩

theorem a37572 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0939.g37572 ⟨trivial, a37571, trivial, trivial⟩

theorem a37573 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0939.g37573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37574 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0939.g37574 ⟨a37573, a37572, trivial, trivial⟩

theorem a37575 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37575 ⟨trivial, a37574, trivial⟩

theorem a37576 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0939.g37576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37577 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0939.g37577 ⟨a37576, a37575, a37569, a37566, trivial⟩

theorem a37578 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37578 ⟨trivial, a37577, trivial⟩

theorem a37579 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0939.g37579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37580 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0939.g37580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37581 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0939.g37581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37582 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37582 ⟨trivial, a37581, trivial⟩

theorem a37583 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0939.g37583 ⟨trivial, a37582, trivial, trivial, a37580, trivial⟩

theorem a37584 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37584 ⟨trivial, a37583, trivial⟩

theorem a37585 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0939.g37585 ⟨trivial, a37584, trivial, trivial, trivial, trivial, a37579, trivial⟩

theorem a37586 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0939.g37586 ⟨a37585, a37578, a37560, a37559, trivial⟩

theorem a37587 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0939.g37587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37588 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37588 ⟨trivial, a37587, trivial⟩

theorem a37589 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0939.g37589 ⟨a37588, a37586, trivial⟩

theorem a37590 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0939.g37590 ⟨trivial, trivial, trivial, trivial⟩

theorem a37591 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37591 ⟨trivial, a37590, trivial⟩

theorem a37592 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0939.g37592 ⟨trivial, a37591, trivial, trivial, trivial, trivial⟩

theorem a37593 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0939.g37593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37594 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37594 ⟨trivial, a37593, trivial⟩

theorem a37595 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0939.g37595 ⟨trivial, a37594, trivial, trivial, trivial, a37592, trivial⟩

theorem a37596 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0939.g37596 ⟨trivial, trivial, trivial, trivial⟩

theorem a37597 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0939.g37597 ⟨trivial, a37596, trivial, trivial, trivial⟩

theorem a37598 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0939.g37598 ⟨trivial, a37597, trivial⟩

theorem a37599 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0939.g37599 ⟨trivial, a37598, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
