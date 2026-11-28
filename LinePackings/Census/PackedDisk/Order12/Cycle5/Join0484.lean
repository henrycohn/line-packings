module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1936
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1937
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1938
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1939
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0483

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a77440 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1936.g77440 ⟨a77439, a77438, a77436, trivial⟩

theorem a77441 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77441 ⟨trivial, a77440, trivial⟩

theorem a77442 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1936.g77442 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77443 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1936.g77443 ⟨trivial, trivial, trivial, trivial⟩

theorem a77444 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1936.g77444 ⟨trivial, trivial, trivial, trivial⟩

theorem a77445 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77445 ⟨trivial, a77444, trivial⟩

theorem a77446 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1936.g77446 ⟨trivial, a77445, trivial, a77443, trivial⟩

theorem a77447 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77447 ⟨trivial, a77446, trivial⟩

theorem a77448 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1936.g77448 ⟨trivial, a77447, trivial, trivial, trivial, trivial, a77442, trivial⟩

theorem a77449 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1936.g77449 ⟨a77448, a77441, a77434, a77433, trivial⟩

theorem a77450 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1936.g77450 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77451 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77451 ⟨trivial, a77450, trivial⟩

theorem a77452 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1936.g77452 ⟨a77451, a77449, trivial⟩

theorem a77453 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1936.g77453 ⟨trivial, trivial, trivial, trivial⟩

theorem a77454 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1936.g77454 ⟨trivial, trivial, trivial, trivial, a77453, trivial⟩

theorem a77455 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1936.g77455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77456 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1936.g77456 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77457 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77457 ⟨trivial, a77456, trivial⟩

theorem a77458 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1936.g77458 ⟨trivial, a77457, trivial, trivial, a77455, trivial⟩

theorem a77459 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77459 ⟨trivial, a77458, trivial⟩

theorem a77460 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1936.g77460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77461 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1936.g77461 ⟨a77460, a77459, trivial, trivial, trivial, trivial, trivial, trivial, a77454, trivial⟩

theorem a77462 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1936.g77462 ⟨a77461, a77452, a77422, a77420, trivial, trivial, a77419, trivial⟩

theorem a77463 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1936.g77463 ⟨a77462, a77404, a77329, a77318, trivial⟩

theorem a77464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1936.g77464 ⟨trivial, trivial, trivial⟩

theorem a77465 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77465 ⟨trivial, a77464, trivial⟩

theorem a77466 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1936.g77466 ⟨trivial, a77465, trivial, trivial⟩

theorem a77467 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1936.g77467 ⟨trivial, trivial, trivial⟩

theorem a77468 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1936.g77468 ⟨trivial, trivial, a77467, trivial⟩

theorem a77469 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77469 ⟨trivial, a77468, trivial⟩

theorem a77470 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1936.g77470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77471 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77471 ⟨trivial, a77470, trivial⟩

theorem a77472 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1936.g77472 ⟨trivial, a77471, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77473 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1936.g77473 ⟨a77472, a77469, trivial, a77466, trivial⟩

theorem a77474 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1936.g77474 ⟨trivial, a77473, trivial⟩

theorem a77475 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1936.g77475 ⟨a77474, a77463, trivial⟩

theorem a77476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1936.g77476 ⟨trivial, trivial, trivial⟩

theorem a77477 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1936.g77477 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77478 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1936.g77478 ⟨a77477, trivial, trivial, trivial⟩

theorem a77479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1936.g77479 ⟨trivial, trivial, a77478, trivial⟩

theorem a77480 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77480 ⟨trivial, a77479, trivial⟩

theorem a77481 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1937.g77481 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1937.g77482 ⟨a77481, a77480, trivial⟩

theorem a77483 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77483 ⟨trivial, a77482, trivial⟩

theorem a77484 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1937.g77484 ⟨trivial, trivial, trivial, trivial⟩

theorem a77485 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77485 ⟨trivial, a77484, trivial⟩

theorem a77486 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1937.g77486 ⟨trivial, a77485, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77487 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1937.g77487 ⟨a77486, a77483, a77476, trivial⟩

theorem a77488 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1937.g77488 ⟨trivial, trivial, trivial, trivial⟩

theorem a77489 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1937.g77489 ⟨trivial, trivial, trivial⟩

theorem a77490 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block1937.g77490 ⟨trivial, a77489, trivial, a77488, trivial, trivial⟩

theorem a77491 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1937.g77491 ⟨trivial, trivial, trivial⟩

theorem a77492 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1937.g77492 ⟨trivial, trivial, a77491, trivial⟩

theorem a77493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1937.g77493 ⟨trivial, trivial, trivial⟩

theorem a77494 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77494 ⟨trivial, a77493, trivial⟩

theorem a77495 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77495 ⟨trivial, a77494, trivial⟩

theorem a77496 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1937.g77496 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77497 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1937.g77497 ⟨a77496, a77495, trivial⟩

theorem a77498 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1937.g77498 ⟨trivial, trivial, trivial⟩

theorem a77499 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77499 ⟨trivial, a77498, trivial⟩

theorem a77500 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77500 ⟨trivial, a77499, trivial⟩

theorem a77501 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1937.g77501 ⟨trivial, trivial, trivial, trivial⟩

theorem a77502 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1937.g77502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a77501, trivial⟩

theorem a77503 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1937.g77503 ⟨a77502, a77500, a77497, trivial⟩

theorem a77504 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77504 ⟨trivial, a77503, trivial⟩

theorem a77505 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1937.g77505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77506 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1937.g77506 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77507 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1937.g77507 ⟨trivial, trivial, trivial, trivial⟩

theorem a77508 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1937.g77508 ⟨trivial, trivial, trivial⟩

theorem a77509 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1937.g77509 ⟨trivial, a77508, trivial, a77507, trivial⟩

theorem a77510 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77510 ⟨trivial, a77509, trivial⟩

theorem a77511 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1937.g77511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77512 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block1937.g77512 ⟨a77511, a77510, trivial, trivial, a77506, trivial, trivial, trivial, a77505, trivial⟩

theorem a77513 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1937.g77513 ⟨a77512, a77504, a77492, a77490, a77487, trivial⟩

theorem a77514 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1937.g77514 ⟨trivial, trivial, trivial, trivial⟩

theorem a77515 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1937.g77515 ⟨trivial, trivial, trivial, trivial⟩

theorem a77516 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1937.g77516 ⟨trivial, trivial, a77515, trivial⟩

theorem a77517 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1937.g77517 ⟨trivial, trivial, trivial, trivial⟩

theorem a77518 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1937.g77518 ⟨trivial, a77517, trivial⟩

theorem a77519 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block1937.g77519 ⟨trivial, a77518, a77516, a77514, trivial⟩

theorem a77520 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1938.g77520 ⟨trivial, trivial, trivial, trivial⟩

theorem a77521 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1938.g77521 ⟨trivial, trivial, trivial, a77520, trivial⟩

theorem a77522 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1938.g77522 ⟨trivial, trivial, a77521, trivial⟩

theorem a77523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1938.g77523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77524 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1938.g77524 ⟨a77523, trivial, trivial⟩

theorem a77525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1938.g77525 ⟨trivial, trivial, trivial⟩

theorem a77526 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1938.g77526 ⟨trivial, trivial, a77525, trivial⟩

theorem a77527 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1938.g77527 ⟨trivial, trivial, trivial, trivial⟩

theorem a77528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1938.g77528 ⟨trivial, trivial, a77527, trivial⟩

theorem a77529 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1938.g77529 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77530 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1938.g77530 ⟨a77529, a77528, trivial⟩

theorem a77531 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1938.g77531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77532 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1938.g77532 ⟨a77531, a77530, trivial⟩

theorem a77533 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1938.g77533 ⟨trivial, a77532, trivial⟩

theorem a77534 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1938.g77534 ⟨trivial, trivial, trivial, trivial⟩

theorem a77535 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1938.g77535 ⟨trivial, a77534, trivial⟩

theorem a77536 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1938.g77536 ⟨trivial, a77535, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77537 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1938.g77537 ⟨a77536, a77533, a77526, a77524, trivial⟩

theorem a77538 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1938.g77538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77539 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1938.g77539 ⟨trivial, trivial, trivial, trivial⟩

theorem a77540 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1938.g77540 ⟨trivial, trivial, a77539, trivial⟩

theorem a77541 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1938.g77541 ⟨trivial, trivial, trivial⟩

theorem a77542 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1938.g77542 ⟨trivial, trivial, trivial, trivial⟩

theorem a77543 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1938.g77543 ⟨a77542, a77541, trivial⟩

theorem a77544 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1938.g77544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77545 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1938.g77545 ⟨a77544, a77543, trivial⟩

theorem a77546 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1938.g77546 ⟨trivial, trivial, trivial⟩

theorem a77547 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1938.g77547 ⟨trivial, trivial, trivial⟩

theorem a77548 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1938.g77548 ⟨trivial, a77547, trivial⟩

theorem a77549 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1938.g77549 ⟨trivial, a77548, trivial⟩

theorem a77550 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1938.g77550 ⟨trivial, a77549, a77546, trivial⟩

theorem a77551 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1938.g77551 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77552 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1938.g77552 ⟨a77551, trivial, trivial⟩

theorem a77553 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1938.g77553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77554 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1938.g77554 ⟨a77553, a77552, trivial⟩

theorem a77555 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1938.g77555 ⟨trivial, a77554, trivial⟩

theorem a77556 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1938.g77556 ⟨trivial, trivial, trivial, trivial⟩

theorem a77557 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1938.g77557 ⟨trivial, trivial, trivial, trivial⟩

theorem a77558 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block1938.g77558 ⟨trivial, trivial, a77557, trivial, trivial, trivial, a77556, trivial⟩

theorem a77559 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1938.g77559 ⟨a77558, a77555, a77550, a77545, trivial⟩

theorem a77560 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77560 ⟨trivial, a77559, trivial⟩

theorem a77561 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1939.g77561 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77562 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1939.g77562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77563 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1939.g77563 ⟨trivial, trivial, a77562, trivial⟩

theorem a77564 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1939.g77564 ⟨trivial, trivial, trivial, trivial⟩

theorem a77565 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1939.g77565 ⟨trivial, trivial, trivial, trivial⟩

theorem a77566 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77566 ⟨trivial, a77565, trivial⟩

theorem a77567 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1939.g77567 ⟨trivial, a77566, trivial, trivial, a77564, trivial⟩

theorem a77568 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77568 ⟨trivial, a77567, trivial⟩

theorem a77569 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1939.g77569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77570 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1939.g77570 ⟨a77569, a77568, a77563, trivial, trivial, trivial, trivial, a77561, trivial⟩

theorem a77571 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1939.g77571 ⟨a77570, a77560, a77540, a77538, a77537, trivial⟩

theorem a77572 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1939.g77572 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77573 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77573 ⟨trivial, a77572, trivial⟩

theorem a77574 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1939.g77574 ⟨a77573, a77571, trivial⟩

theorem a77575 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1939.g77575 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77576 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1939.g77576 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77577 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77577 ⟨trivial, a77576, trivial⟩

theorem a77578 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1939.g77578 ⟨trivial, a77577, trivial, trivial, trivial, a77575, trivial⟩

theorem a77579 : GoodAt (mkPar 12 5) tab12 [4, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1939.g77579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77580 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1939.g77580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77581 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1939.g77581 ⟨trivial, trivial, a77580, trivial⟩

theorem a77582 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1939.g77582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77583 : GoodAt (mkPar 12 5) tab12 [2, 6, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77583 ⟨trivial, a77582, trivial⟩

theorem a77584 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1939.g77584 ⟨trivial, a77583, a77581, trivial, trivial⟩

theorem a77585 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1939.g77585 ⟨trivial, trivial, trivial, trivial⟩

theorem a77586 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77586 ⟨trivial, a77585, trivial⟩

theorem a77587 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1939.g77587 ⟨trivial, a77586, trivial, trivial, trivial, trivial⟩

theorem a77588 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1939.g77588 ⟨trivial, trivial, trivial, trivial⟩

theorem a77589 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1939.g77589 ⟨trivial, trivial, trivial, trivial⟩

theorem a77590 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1939.g77590 ⟨trivial, trivial, trivial, trivial⟩

theorem a77591 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77591 ⟨trivial, a77590, trivial⟩

theorem a77592 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block1939.g77592 ⟨trivial, a77591, a77589, trivial, a77588, trivial⟩

theorem a77593 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77593 ⟨trivial, a77592, trivial⟩

theorem a77594 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1939.g77594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77595 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1939.g77595 ⟨a77594, a77593, trivial, trivial, trivial, a77587, trivial⟩

theorem a77596 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1939.g77596 ⟨trivial, a77595, trivial⟩

theorem a77597 : GoodAt (mkPar 12 5) tab12 [6, 9, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1939.g77597 ⟨trivial, trivial, trivial, trivial⟩

theorem a77598 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1939.g77598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77599 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1939.g77599 ⟨a77598, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
